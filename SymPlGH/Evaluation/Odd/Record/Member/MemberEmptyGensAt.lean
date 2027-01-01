module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberTablesAt
public import SymPlGH.Evaluation.Odd.Record.Member.MemberEmptyGens
public import SymPlGH.Evaluation.Odd.Record.Cut.CutMemberPerAt
public import SymPlGH.Evaluation.Odd.Record.JoinTreePrintAt

/-!
# The tables of the cut members for every list of coloured generators, at a member of a family

See Section 15.

At a member of a family over an abstract action, the entry of a member with generators of the empty word is the entry
for the generators of nonempty words, its first table multiplied by the scalar of the exponent list
(`MemberProgAt.memberWF`, with `PhaseComp.cutMember_wordGens`). The program `MemberProgAt.tablesWP`
(`MemberProgAt.tablesWP_run`) computes, from the input of the tree format, the two lists of basis indices and the
labels, the word of pieces and its colour codes, the value of the root of the physical comb of the word and the vector
tables of its physical combs with one label each (`MemberProgAt.rootPP`, `MemberProgAt.vtabOnePAt`), and then the entry
of every member of the canonical family in the order of `familyIndex`; at the empty word the entries are constants
(`PhaseComp.entries_nil`). Its entries are those of the cut members (`PhaseWire.entriesW_specAt`). Hence
`MemberTablesPer` and `CutMemberTables` hold at the member for every list of coloured generators
(`PhaseWire.memberTablesPer_cutMembersAt`, `PhaseWire.cutMemberTables_cutMembersAt`): from the letter elements with
their unit expansions, exchange tables and generator expansions, the neutral comb with the fold program computing it,
and the physical comb with the cap of its fold.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinProg KeyProg CombProg CheckProgram
open CombExt (pfx clsPfx)
open VerShared (opCoords classAverageOp)
open scoped BigOperators

namespace MemberProgAt

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws) {d : ℕ}
  (foldN : Program (List (ℕ × ℕ)) (List (CVal L)) (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
    (listBitEncoding (CVB L)))
  {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A)
  (Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K)
  (Pi : (W : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (W.map V.base)) (R.Reg × WordIdx R.letterDim (W.map V.base)) L.K)
  {M : ℕ} (eι : F.ι ≃ Fin M) (i₀ : F.ι) (K : ℕ)

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "PL" => listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
local notation "K3" => listBitEncoding (listBitEncoding (listBitEncoding (Presentation.bitEncoding (recPres L))))
local notation "VT" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
  (Presentation.bitEncoding (recPres L)))))
local notation "OB" => CapRead.readInBits (recPres L)

/-! ## The physical root of the target word -/

/-- The value of the root of the physical comb as a program. -/
def rootPP : Program (List (ℕ × ℕ) × List (List (ℕ × ℕ))) (CVal L) IB (CVB L) :=
  (getAt (CVB L) cdflt).comp ((constant IB NB 0).fanout (PhaseFamily.combFoldPAt Wa F Xs Pi eι i₀ K))

/-- Running the root program at a member computes the root phase function of the wire data on the
given pairs and labels. -/
theorem rootPP_run (prs : List (ℕ × ℕ)) (labs : List (List (ℕ × ℕ))) :
    (rootPP V Wa F Xs Pi eι i₀ K).run (prs, labs) = PhaseWire.rootPF Wa F Xs Pi eι i₀ K prs labs := by
  simp only [rootPP, PhaseWire.rootPF, Program.comp_run, Program.fanout_run, constant_run, selectFramedListGetD_run,
    List.getD_eq_getElem?_getD]

/-- The vector tables of the physical comb of a word with one label, from the label and the pairs of the word. -/
def vtabOnePAt : Program (List (ℕ × ℕ) × List (ℕ × ℕ)) (VTab L.K) (prodBitEncoding PL PL) VT :=
  (projectFirst VT labelsBits).comp ((projectSecond _ (prodBitEncoding VT labelsBits)).comp
    ((projectFirst (nodeValBits (recPres L)) (CombExt.combEBits (recPres L))).comp
      ((rootPP V Wa F Xs Pi eι i₀ K).comp
        ((projectSecond PL PL).fanout ((singletonFramedList PL).comp (projectFirst PL PL))))))

/-- Running the one-vertex table program at a member gives the vertex table component of the root
phase function at a single label. -/
theorem vtabOnePAt_run (ℓ prs : List (ℕ × ℕ)) :
    (vtabOnePAt V Wa F Xs Pi eι i₀ K).run (ℓ, prs) = (PhaseWire.rootPF Wa F Xs Pi eι i₀ K prs [ℓ]).1.2.1 := by
  simp only [vtabOnePAt, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    singletonFramedList_run, rootPP_run]

/-! ## The entries of the members with generators of the empty word -/

variable {K' : Type} (flags : List Bool) (cs : List L.K) (T : CheckTables K') (sw : List ℕ)
  (copyTab : List (List ℕ × List L.K)) (ueTab : List (List L.K)) (etTab : List (List L.K))

/-- **The entry of a member with generators of the empty word**: the entry of the member of the generators of nonempty
words with their exponents, its first table multiplied by the scalar of the exponent list. -/
def memberWF (ks : List ℕ) (ctx : MemberProg.Ctx L) : CapRead.ReadIn L.K :=
  VerificationData.scaleEntry (((cs.zip ks).map fun p => p.1 ^ p.2).prod)
    (memberF V foldN T sw copyTab ueTab etTab (d := d) (((flags.zip ks).filter fun p => p.1).map Prod.snd) ctx)

/-- The entry of a member with generators of the empty word, as a program. -/
def memberWP : Program (List ℕ × MemberProg.Ctx L) (CapRead.ReadIn L.K) (MemberProg.inBits L) OB :=
  let ks : Program _ (List ℕ) (MemberProg.inBits L) NL := projectFirst NL (MemberProg.ctxBits L)
  let ctx : Program _ (MemberProg.Ctx L) (MemberProg.inBits L) (MemberProg.ctxBits L) :=
    projectSecond NL (MemberProg.ctxBits L)
  let u : Program _ (List ℕ) (MemberProg.inBits L) NL := (projectFirst NL _).comp ctx
  let c := (MemberProg.expScalarProgram cs).comp (ks.fanout u)
  let e := (memberP V foldN T sw copyTab ueTab etTab (d := d)).comp
    (((MemberProg.wordExpsProgram flags).comp ks).fanout ctx)
  MemberProg.scaleEntryProgram.comp (c.fanout e)

/-- Running the member program at a member, on exponents whose flagged entries match the generator
word, computes the member's table entries for the list of coloured generators. -/
theorem memberWP_run (hd : 0 < d) (ks : List ℕ) (ctx : MemberProg.Ctx L) (hf : flags.length = ks.length)
    (hc : cs.length = ks.length) (hks : (((flags.zip ks).filter fun p => p.1).map Prod.snd).length = T.gWord.length)
    (hk : ∀ k ∈ ks, k ≤ ctx.1.length) (hgl : ∀ i, (T.gWord.getD i []).length ≤ (T.gCol.getD i []).length) :
    (memberWP V foldN flags cs T sw copyTab ueTab etTab (d := d)).run (ks, ctx) =
      memberWF V foldN flags cs T sw copyTab ueTab etTab (d := d) ks ctx := by
  simp only [memberWP, memberWF, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    MemberProg.scaleEntryProgram_run, MemberProg.expScalarProgram_run cs ks ctx.1 hc hk, MemberProg.wordExpsProgram_run flags ks hf]
  rw [memberP_run V foldN T sw copyTab ueTab etTab hd _ ctx hks (fun k hk' => hk k (by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk'
    exact (List.of_mem_zip (List.mem_filter.1 hp).1).2)) hgl]

variable (N : ℕ) (sws : List (List ℕ)) (emp : List (Tab L.K × ℕ)) (vb₀ : List (List (List L.K)))

/-- **The tables of the members at a word with generators of the empty word**, from the codes of its pieces, its two
lists of basis indices and the labels: the entries `memberWF` of the members of the canonical family, enumerated as
in `familyIndex`, with the physical root of the word, and the constant entries `emp` at the empty word. -/
def tablesWU (u sxs sys : List ℕ) (labs : List (List (ℕ × ℕ))) : List (CapRead.ReadIn L.K) :=
  let prs := colourPairsProgram.run (u, (sxs, sys))
  let ctx : MemberProg.Ctx L := (u, (colourCodesProgram.run (u, (sxs, sys)),
    (PhaseWire.rootPF Wa F Xs Pi eι i₀ K prs [],
      (labs.map fun ℓ => (PhaseWire.rootPF Wa F Xs Pi eι i₀ K prs [ℓ]).1.2.1).flatten)))
  if 0 < u.length then ((expVectors u.length N).map List.ofFn).flatMap fun ks =>
      sws.map fun sw => memberWF V foldN flags cs T sw copyTab ueTab etTab (d := d) ks ctx
  else emp.map fun e => (e, labs.map fun _ => vb₀)

variable (P : PhaseRecipe R laws) {dc : ℕ} (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)
  (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)

/-- **The tables of the members with generators of the empty word as a program.** -/
def tablesWP : Program (MemberProg.TabIn P pc hpc) (List (CapRead.ReadIn L.K)) (MemberProg.tabInBits P pc hpc)
    (listBitEncoding OB) :=
  let XB := MemberProg.tabInBits P pc hpc
  let RB := MemberProg.rawBits P pc hpc
  let inp := projectFirst (prodBitEncoding RB (prodBitEncoding NL NL)) labelsBits
  let labsP := projectSecond (prodBitEncoding RB (prodBitEncoding NL NL)) labelsBits
  let pcs := (R.rawPiecesInputProgram laws P pc hpc R.slotAct pa).comp
    ((projectFirst RB (prodBitEncoding NL NL)).comp inp)
  let idx := (projectSecond RB (prodBitEncoding NL NL)).comp inp
  let prs := colourPairsProgram.comp (pcs.fanout idx)
  let cl := colourCodesProgram.comp (pcs.fanout idx)
  let vU := (rootPP V Wa F Xs Pi eι i₀ K).comp (prs.fanout (constant XB labelsBits []))
  let vtabs := (flattenFramedList K3).comp ((mapFramedList (vtabOnePAt V Wa F Xs Pi eι i₀ K)).comp
    ((attachRetainedToFramedList PL PL).comp (labsP.fanout prs)))
  let ctx : Program (MemberProg.TabIn P pc hpc) (MemberProg.Ctx L) XB (MemberProg.ctxBits L) :=
    pcs.fanout (cl.fanout (vU.fanout vtabs))
  let members := (flattenFramedList OB).comp ((mapFramedList (listFixedPrograms (MemberProg.inBits L) OB
      (sws.map fun sw => memberWP V foldN flags cs T sw copyTab ueTab etTab (d := d)))).comp
    ((attachRetainedToFramedList NL (MemberProg.ctxBits L)).comp (((expListsProgram N).comp pcs).fanout ctx)))
  let empty := listFixedPrograms XB OB (emp.map fun e =>
    (constant XB _ e).fanout ((mapFramedList (constant PL K3 vb₀)).comp labsP))
  kIf (listBitEncoding OB) (kLt (kConst 0) ((lengthFramedList NB).comp pcs)) members empty

/-- **The program prints the tables of the members with generators of the empty word**, for flags and scalars of
`N` generators, generator tables of the generators of nonempty words with class codes for every letter, and
`0 < d`. -/
theorem tablesWP_run (hd : 0 < d) (hf : flags.length = N) (hc : cs.length = N)
    (hT : ∀ ks : List ℕ, ks.length = N → (((flags.zip ks).filter fun p => p.1).map Prod.snd).length = T.gWord.length)
    (hgl : ∀ i, (T.gWord.getD i []).length ≤ (T.gCol.getD i []).length) (raw : MemberProg.RawIn P pc hpc)
    (sxs sys : List ℕ) (labs : List (List (ℕ × ℕ))) :
    (tablesWP V foldN Wa F Xs Pi eι i₀ K flags cs T copyTab ueTab etTab N sws emp vb₀ P pc hpc pa (d := d)).run
        ((raw, (sxs, sys)), labs) =
      tablesWU V foldN Wa F Xs Pi eι i₀ K flags cs T copyTab ueTab etTab N sws emp vb₀ (d := d)
        (R.rawPieces (R.physCodes pc hpc) pa raw.2.1) sxs sys labs := by
  simp only [tablesWP, tablesWU, kIf_run, kLt_run, kConst, constant_run, Program.comp_run, Program.fanout_run,
    lengthFramedList_run, rawPiecesInputProgram_run, projectFirst_run, projectSecond_run, Nat.blt_eq,
    flattenFramedList_run, mapFramedList_run, attachRetainedToFramedList_run, rootPP_run, List.map_map,
    Function.comp_def, vtabOnePAt_run]
  split_ifs with h
  · simp only [expListsProgram_run, List.map_map, List.flatMap_def, Function.comp_def]
    congr 1
    refine List.map_congr_left fun n hn => ?_
    simp only [listFixedPrograms_run, List.map_map, Function.comp_def]
    refine List.map_congr_left fun sw _ => ?_
    have hlen : (List.ofFn n).length = N := List.length_ofFn
    exact memberWP_run V foldN flags cs T sw copyTab ueTab etTab hd _ _ (by rw [hf, hlen])
      (by rw [hc, hlen]) (hT _ hlen) (fun k hk => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hk
        exact CheckProgram.mem_expVectors hn j) hgl
  · simp only [listFixedPrograms_run, List.map_map, Function.comp_def]
    rfl

end MemberProgAt

namespace PhaseWire

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerShared R laws} {A : PhaseAction V} {Wa : PhaseWire A} {F : PhaseFamily A} {d : ℕ}
  {Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K}
  {Pi : (W : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (W.map V.base)) (R.Reg × WordIdx R.letterDim (W.map V.base)) L.K}
  {M : ℕ} {eι : F.ι ≃ Fin M} {i₀ : F.ι} {K : ℕ}

/-- **The tables at a word for every list of generators** (Section 15), at a member of a family:
with generators of the empty word, the tables of the members at a word with two basis tuples and a corner of its
colour class map are the tables of the cut members, each in a corner family of the word of its own, and their vector
tables at the labels. -/
theorem entriesW_specAt (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hlive : F.LivePropagates) (hAL : ∀ i, (F.F i).ActionLaws) (hlive₀ : ∀ p, (F.F i₀).Live p)
    (hpass : (F.F i₀).CompPasses) (hd : 0 < d) {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (hxs : ∀ b g, A.IsOE [b] (xs b g)) {ue : Fin V.pieces → List L.K} (hue : ∀ b, (ue b).length = d)
    (hunit : ∀ b, ∑ g ∈ Finset.range d, (ue b).getD g 0 • xs b g = (PhaseComp.NMor.unitWord (F.F i₀) [b]).1)
    (Etab : Fin V.pieces → Fin V.pieces → ℕ → ℕ → ℕ → ℕ → L.K)
    (hE : ∀ α γ g h, g < d → h < d →
      ocomp laws (PhaseComp.NMor.symm (F.F i₀) α γ).1 (A.sTen (xs α g) (xs γ h)) =
        ((List.range d).flatMap fun h' => (List.range d).map fun g' =>
          Etab α γ g h h' g' • A.sTen (xs γ h') (xs α g')).sum)
    {ρ : PhaseComp.ElemRep A} {letCut : List (Fin V.pieces) → R.Reg → L.K}
    {StN : PhaseComp.ElemStaticR (F.F i₀) ρ (fun _ => True) V.Colour d}
    {foldN : Program (List (ℕ × ℕ)) (List (CVal L)) (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
      (listBitEncoding (CVB L))}
    (hΛN : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → V.Colour) (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)),
      (∀ i j, cl i = cl j → a i = a j) →
      (∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k))) →
        PhaseComp.ElemLawsR (fun _ => True) letCut StN a cl Dn xs)
    (hfoldN : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → V.Colour) (k : ℕ) (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)),
      PhaseComp.ElemLawsR (fun _ => True) letCut StN a cl Dn xs →
        foldN.run ((List.range (k + 1)).map fun i => ((a i).val, V.colourCode (cl i))) =
          [(PhaseComp.combTreeKR StN a cl (k + 1)).eval R.conj (Fintype.card R.Reg)
            (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)])
    (hKP : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → V.Colour) (k : ℕ) (labs : List (List (ℕ × ℕ))),
      labs.length ≤ 1 → ∀ Dn : ∀ k, (F.F i₀).NMor [] (pfx a k),
      ElemLaws Wa (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ V.colourCode
        V.colourCode_injective) a cl Dn xs →
      (PhaseFamily.combFoldPAt Wa F Xs Pi eι i₀ K).run
          (((List.range (k + 1)).map fun i => ((a i).val, V.colourCode (cl i))), labs) =
        [(PhaseFamily.combTreeK (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀
          V.colourCode V.colourCode_injective) a cl (k + 1)).eval R.conj (Fintype.card R.Reg)
            (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)])
    (hΛP : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → V.Colour) (k : ℕ) (labs : List (List (ℕ × ℕ)))
      (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)), labs.length ≤ 1 → (∀ i j, cl i = cl j → a i = a j) →
      (∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k))) →
        ElemLaws Wa (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ V.colourCode
          V.colourCode_injective) a cl Dn xs)
    {P : PhaseRecipe R laws} (Rz : (F.F i₀).Realization P)
    (gens : List ((F.F i₀).ColouredGen V.Colour V.colourLetter))
    (β : (F.F i₀).ColouredGen V.Colour V.colourLetter → List L.K)
    (hβ : ∀ g ∈ PhaseComp.wordGens gens, (β g).length = d ^ g.word.length)
    (hexp : ∀ g ∈ PhaseComp.wordGens gens, ∀ (b : Fin V.pieces) (w : List (Fin V.pieces)) (hw : g.word = b :: w),
      A.castW hw g.state.1 = ((CChain.idxs d (w.length + 1)).map fun h =>
        (β g).getD (CChain.codeOf d h) 0 • A.rten1 xs b w h).sum)
    (bs : List (V.Colour → Bool)) (U : List (Fin V.pieces)) (sx sy : WordIdx V.spin U) (D : (F.F i₀).NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U (V.colourOf U sx sy))) (labs : List (List (ℕ × ℕ))) :
    ∃ (ks : Fin ((PhaseComp.cutMembers (F.F i₀) gens bs U (V.colourOf U sx sy) D).map
          fun m => atUnit (R.regAlgebra laws) (A.act U m)).length → ℕ)
      (gs : ∀ j, Fin (ks j) → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K),
      (∀ j, IsCornerFamily laws (PhaseComp.stateMat U D) (gs j)) ∧
      MemberProgAt.tablesWU V foldN Wa F Xs Pi eι i₀ K (PhaseComp.wordFlags gens) (gens.map PhaseComp.genScalar)
          (PhaseComp.checkTablesOf Rz (PhaseComp.wordGens gens) V.colourCode)
          ((PhaseComp.wordGens gens).map fun g => (g.word.map Fin.val, β g))
          (ueTabOf ue) (etTabOf d Etab) gens.length (bs.map (swCodes V.colourCode))
          (PhaseComp.nilTabs (F.F i₀) gens bs) (PhaseComp.nilVBlk (F.F i₀) V.Colour) (d := d)
          (U.map Fin.val) (wordIdxNats sx) (wordIdxNats sy) labs =
        List.ofFn fun j => ((semTab R (gs j)
          [((PhaseComp.cutMembers (F.F i₀) gens bs U (V.colourOf U sx sy) D).map
            fun m => atUnit (R.regAlgebra laws) (A.act U m)).get j, 1], 1),
          vTab R (gs j) (labs.map (ambVec laws (U.map V.base)))) := by
  classical
  have hgens' : ∀ g ∈ PhaseComp.wordGens gens, g.word ≠ [] := fun g hg => by
    simpa using (List.mem_filter.1 hg).2
  rcases Nat.eq_zero_or_pos U.length with h0 | hU0
  · obtain rfl : U = [] := List.length_eq_zero_iff.1 h0
    simp only [MemberProgAt.tablesWU, List.map_nil, List.length_nil, Nat.lt_irrefl, ↓reduceIte]
    exact PhaseComp.entries_nil hA (hAL i₀) gens bs sx sy D hD labs
  · have hp : 0 < (U.map Fin.val).length := by rw [List.length_map]; exact hU0
    have hpr : colourPairsProgram.run (U.map Fin.val, (wordIdxNats sx, wordIdxNats sy)) =
        (U.map Fin.val).zip ((List.ofFn (V.colourOf U sx sy)).map V.colourCode) := by
      rw [List.map_ofFn]
      exact VerShared.colourPairsProgram_run (V := V) U sx sy
    have hcc : colourCodesProgram.run (U.map Fin.val, (wordIdxNats sx, wordIdxNats sy)) =
        (List.ofFn (V.colourOf U sx sy)).map V.colourCode := by
      rw [List.map_ofFn]
      exact VerShared.colourCodesProgram_run (V := V) U sx sy
    have hlU : (U.map Fin.val).length = U.length := by rw [List.length_map]
    simp only [MemberProgAt.tablesWU, hp, ↓reduceIte]
    rw [hpr, hcc, hlU, flatMap_expVectors_eq_familyIndex]
    refine VerificationData.exists_tables_ofFn _ _ (fun m => atUnit (R.regAlgebra laws) (A.act U m)) _ _ _
      fun nb _ => ?_
    obtain ⟨n, b⟩ := nb
    have hlen : (PhaseComp.wordExps gens (List.ofFn n)).length = (PhaseComp.wordGens gens).length :=
      PhaseComp.length_wordExps gens _ List.length_ofFn
    have hn' := VerificationData.ofFn_getD_eq hlen
    obtain ⟨k, g, hg, hF'⟩ := memberF_specAt hA hF hW hC hlive hAL V.colourCode V.colourCode_injective hlive₀ hpass hd
      hxs hue hunit Etab hE hΛN hfoldN hKP hΛP Rz (PhaseComp.wordGens gens) hgens' β hβ hexp U hU0 _
      (V.colourLetter_colourOf U sx sy) D hD labs ((fun j => (PhaseComp.wordExps gens (List.ofFn n)).getD j 0), b)
    refine ⟨k, g, hg, ?_⟩
    show VerificationData.scaleEntry (PhaseComp.expScalar gens (List.ofFn n))
      (MemberProgAt.memberF V foldN (PhaseComp.checkTablesOf Rz (PhaseComp.wordGens gens) V.colourCode)
        (swCodes V.colourCode b) ((PhaseComp.wordGens gens).map fun g => (g.word.map Fin.val, β g)) (ueTabOf ue)
        (etTabOf d Etab) (d := d) (PhaseComp.wordExps gens (List.ofFn n)) _) = _
    rw [← hn', hF', VerificationData.scaleEntry_semTab, ← PhaseComp.atUnit_act_smul,
      ← PhaseComp.cutMember_wordGens hA U _ gens D n b _ hn']

/-- **The tables of the cut members, member by member, for every list of coloured generators** (Lemma 15.24;
`MemberTablesPer`), at a member `i₀` of a family over an abstract action whose pieces it reads and whose cut passes
the letter algebras: from letter elements with their unit expansions, exchange tables and generator expansions, a
neutral comb over a representation whose fold a program computes, and the physical comb with the cap of its fold. -/
theorem memberTablesPer_cutMembersAt (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hlive : F.LivePropagates) (hAL : ∀ i, (F.F i).ActionLaws) (hlive₀ : ∀ p, (F.F i₀).Live p)
    (hpass : (F.F i₀).CompPasses) (P : PhaseRecipe R laws) {dc : ℕ} (pc : R.Perms → Fin dc)
    (hpc : Function.Injective pc) (Rl : (F.F i₀).Realizes P (R.recordTreeEncodingV laws P pc hpc R.slotAct))
    (gens : List ((F.F i₀).ColouredGen V.Colour V.colourLetter)) (bs : List (V.Colour → Bool))
    {xs : (b : Fin V.pieces) → ℕ → A.St [b]} {ue : Fin V.pieces → List L.K}
    (Etab : Fin V.pieces → Fin V.pieces → ℕ → ℕ → ℕ → ℕ → L.K)
    (β : (F.F i₀).ColouredGen V.Colour V.colourLetter → List L.K) (hd : 0 < d) (hxs : ∀ b g, A.IsOE [b] (xs b g))
    (hue : ∀ b, (ue b).length = d)
    (hunit : ∀ b, ∑ g ∈ Finset.range d, (ue b).getD g 0 • xs b g = (PhaseComp.NMor.unitWord (F.F i₀) [b]).1)
    (hE : ∀ α γ g h, g < d → h < d →
      ocomp laws (PhaseComp.NMor.symm (F.F i₀) α γ).1 (A.sTen (xs α g) (xs γ h)) =
        ((List.range d).flatMap fun h' => (List.range d).map fun g' =>
          Etab α γ g h h' g' • A.sTen (xs γ h') (xs α g')).sum)
    (hβ : ∀ g ∈ gens, g.word ≠ [] → (β g).length = d ^ g.word.length)
    (hexp : ∀ g ∈ gens, ∀ (b : Fin V.pieces) (w : List (Fin V.pieces)) (hw : g.word = b :: w),
      A.castW hw g.state.1 = ((CChain.idxs d (w.length + 1)).map fun h =>
        (β g).getD (CChain.codeOf d h) 0 • A.rten1 xs b w h).sum)
    {ρ : PhaseComp.ElemRep A} {letCut : List (Fin V.pieces) → R.Reg → L.K}
    {StN : PhaseComp.ElemStaticR (F.F i₀) ρ (fun _ => True) V.Colour d}
    {foldN : Program (List (ℕ × ℕ)) (List (CVal L)) (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
      (listBitEncoding (CVB L))}
    (hΛN : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → V.Colour) (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)),
      (∀ i j, cl i = cl j → a i = a j) →
      (∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k))) →
        PhaseComp.ElemLawsR (fun _ => True) letCut StN a cl Dn xs)
    (hfoldN : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → V.Colour) (k : ℕ) (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)),
      PhaseComp.ElemLawsR (fun _ => True) letCut StN a cl Dn xs →
        foldN.run ((List.range (k + 1)).map fun i => ((a i).val, V.colourCode (cl i))) =
          [(PhaseComp.combTreeKR StN a cl (k + 1)).eval R.conj (Fintype.card R.Reg)
            (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)])
    (hKP : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → V.Colour) (k : ℕ) (labs : List (List (ℕ × ℕ))),
      labs.length ≤ 1 → ∀ Dn : ∀ k, (F.F i₀).NMor [] (pfx a k),
      ElemLaws Wa (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ V.colourCode
        V.colourCode_injective) a cl Dn xs →
      (PhaseFamily.combFoldPAt Wa F Xs Pi eι i₀ K).run
          (((List.range (k + 1)).map fun i => ((a i).val, V.colourCode (cl i))), labs) =
        [(PhaseFamily.combTreeK (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀
          V.colourCode V.colourCode_injective) a cl (k + 1)).eval R.conj (Fintype.card R.Reg)
            (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)])
    (hΛP : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → V.Colour) (k : ℕ) (labs : List (List (ℕ × ℕ)))
      (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)), labs.length ≤ 1 → (∀ i j, cl i = cl j → a i = a j) →
      (∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k))) →
        ElemLaws Wa (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ V.colourCode
          V.colourCode_injective) a cl Dn xs) :
    PhaseComp.MemberTablesPer Rl (fun U cls D => PhaseComp.cutMembers (F.F i₀) gens bs U cls D) := by
  classical
  have hN : (PhaseComp.checkTablesOf Rl.realization (PhaseComp.wordGens gens) V.colourCode).gWord.length =
      (PhaseComp.wordGens gens).length := by
    simp [PhaseComp.checkTablesOf]
  have hgl : ∀ i, ((PhaseComp.checkTablesOf Rl.realization (PhaseComp.wordGens gens) V.colourCode).gWord.getD i
      []).length ≤
      ((PhaseComp.checkTablesOf Rl.realization (PhaseComp.wordGens gens) V.colourCode).gCol.getD i []).length :=
    fun i => by
      simp only [PhaseComp.checkTablesOf]
      rcases lt_or_ge i (PhaseComp.wordGens gens).length with h | h
      · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h)]
        simp
      · rw [List.getD_eq_default _ _ (by simpa using h)]
        exact Nat.zero_le _
  have hT : ∀ ks : List ℕ, ks.length = gens.length →
      ((((PhaseComp.wordFlags gens).zip ks).filter fun p => p.1).map Prod.snd).length =
        (PhaseComp.checkTablesOf Rl.realization (PhaseComp.wordGens gens) V.colourCode).gWord.length :=
    fun ks hks => (PhaseComp.length_wordExps gens ks hks).trans hN.symm
  unfold PhaseComp.MemberTablesPer
  refine ⟨MemberProgAt.tablesWP V foldN Wa F Xs Pi eι i₀ K (PhaseComp.wordFlags gens) (gens.map PhaseComp.genScalar)
    (PhaseComp.checkTablesOf Rl.realization (PhaseComp.wordGens gens) V.colourCode)
    ((PhaseComp.wordGens gens).map fun g => (g.word.map Fin.val, β g)) (ueTabOf ue) (etTabOf d Etab) gens.length
    (bs.map (swCodes V.colourCode)) (PhaseComp.nilTabs (F.F i₀) gens bs) (PhaseComp.nilVBlk (F.F i₀) V.Colour)
    P pc hpc Rl.selAt (d := d), fun x _ hr hdx ht sx sy D hD labs => ?_⟩
  have hpcs := R.rawPieces_raw laws P pc hpc x hr ht Rl.selAt
  rw [← Rl.pieceWord_sel x hdx] at hpcs
  obtain ⟨ks, gs, hg, heq⟩ := entriesW_specAt hA hF hW hC hlive hAL hlive₀ hpass hd hxs hue hunit Etab hE hΛN
    hfoldN hKP hΛP Rl.realization gens β
    (fun g hg => hβ g (List.mem_filter.1 hg).1 (by simpa using (List.mem_filter.1 hg).2))
    (fun g hg => hexp g (List.mem_filter.1 hg).1) bs (Rl.pieceWord x) sx sy D hD labs
  refine ⟨ks, gs, hg, (MemberProgAt.tablesWP_run V foldN Wa F Xs Pi eι i₀ K _ _ _ _ _ _ _ _ _ _ P pc hpc Rl.selAt hd
    (by simp) (by simp) hT hgl _ _ _ _).trans ?_⟩
  rw [hpcs]
  exact heq

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
