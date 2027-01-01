module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripSiteP
public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsBase

/-!
# The values of the copies of the strips as programs (Section 14.10, Lemma 14.47; Lemma 14.37)

The product of a list of values is a fold (`valProdP`). The member of an occurrence of a flattened node
(`Record.memberValD`) is a program on the full context of the values of `D⁺` (`memberValDP`, `memberValDP_run`), and so
is the product of the values of a list of decorations (`decoProdP`, `decoProdP_run`, from the values of the decorations
`decoValsP`). So the value of a letter of the copy of a strip (`Record.privStripVal`, at the values of the starts of
`D⁺`) is a program (`privStripValP`, `privStripValP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB ifProgram ifProgram_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run inProgram inProgram_run entProgram entProgram_run)

/-! ## Products of values -/

section Prod

variable {V : Type} [Group V] [Fintype V]

theorem foldl_mul_eq : ∀ (l : List V) (s : V), l.foldl (fun s x => s * x) s = s * l.prod
  | [], s => by simp
  | x :: l, s => by rw [List.foldl_cons, foldl_mul_eq l, List.prod_cons, mul_assoc]

theorem mulFinP_size (s x : V) :
    (valB V).size ((mulFinP (V := V)).run (s, x)) ≤ (valB V).size s + 0 * (valB V).size x +
      finBitEncodingUniformBound (Fintype.card V) := by
  have := finTypeBits_size_le V (s * x)
  show (finTypeBits V).size (s * x) ≤ (finTypeBits V).size s + 0 * (finTypeBits V).size x +
    finBitEncodingUniformBound (Fintype.card V)
  omega

/-- **The product of a list of values**, as a program. -/
def valProdP {I : Type} {eI : BitEncoding I} (l : Program I (List V) eI (listBitEncoding (valB V))) :
    Program I V eI (valB V) :=
  (linFold (valB V) (valB V) (mulFinP (V := V)) 0 (finBitEncodingUniformBound (Fintype.card V)) mulFinP_size).comp
    ((constant _ (valB V) 1).fanout l)

@[simp] theorem valProdP_run {I : Type} {eI : BitEncoding I} (l : Program I (List V) eI (listBitEncoding (valB V)))
    (i : I) : (valProdP l).run i = (l.run i).prod := by
  simp only [valProdP, Program.comp_run, Program.fanout_run, constant_run, linFold_run, mulFinP_run]
  rw [foldl_mul_eq, one_mul]

end Prod

/-! ## The members and the products of the decorations -/

section Vals

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) {RT : RecordDatum P.L} {G : Type}
  [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (P.X.letterOf x).val)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- **The member of an occurrence of a flattened node** (`Record.memberValD`) at the leaf `o` and the port `q`, as a
program on the full context. -/
def memberValDP {I : Type} {eI : BitEncoding I} (q1 o : Program I ℕ eI NB) (qb : Program I Bool eI BB)
    (fc : Program I (FC G VG) eI (fcB G VG)) : Program I VG eI (valB VG) :=
  let Bc : Program I OB eI OBB := o.fanout ((natProgram 0).fanout ((natProgram 0).fanout qb))
  let inv : Program VG VG (valB VG) (valB VG) := ofFiniteDomain _ _ fun x => x⁻¹
  let rootPart : Program I VG eI (valB VG) :=
    EvenProg.optCaseE (rootPieceIdxP (P := P) q1 Bc (fCc fc))
      (prefixValP TL hτ letterP letter_run (inProgram q1) (projectFirst _ _) (inProgram (fRv fc)) (inProgram (fSvc fc)) (inProgram (fCc fc)))
      (constant _ _ 1)
  (mulFinP (V := VG)).comp (rootPart.fanout (inv.comp (refOfP TL hτ letterP letter_run q1 fc)))

theorem memberValDP_run {I : Type} {eI : BitEncoding I} (q1 o : Program I ℕ eI NB) (qb : Program I Bool eI BB)
    (fc : Program I (FC G VG) eI (fcB G VG)) (z : I) (r : Record) (y : List (Fin d))
    (hfc : fc.run z = Record.fullCtx Cat K TL hτ code r y) :
    (memberValDP TL hτ letterP letter_run q1 o qb fc).run z =
      Record.memberValD Cat K TL hτ code r y (q1.run z) ⟨o.run z, 0, 0, qb.run z⟩ := by
  have hs : (fSvc fc).run z = Record.valCtx Cat K TL hτ code r y := by simp [hfc, Record.fullCtx]
  have hcc : (fc.run z).1.2.2 = Record.cctx Cat K r := by simp [hfc, Record.fullCtx]
  have hrv : (fc.run z).2.2.1 = ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1) := by
    simp [hfc, Record.fullCtx]
  simp only [memberValDP, Program.comp_run, Program.fanout_run, mulFinP_run, ofFiniteDomain_run,
    refOfP_run Cat K TL hτ code letterP letter_run _ fc z r y hfc, EvenProg.optCaseE_run, rootPieceIdxP_run,
    projectFirst_run, projectSecond_run, natProgram_run, constant_run]
  simp only [hcc]
  rw [show ((o.run z, 0, 0, qb.run z) : OB) = (⟨o.run z, 0, 0, qb.run z⟩ : OccBlock).code from rfl,
    rootPieceIdxC_eq, refAtC'_eq, refAt_refTable]
  unfold Record.memberValD
  cases Record.rootPieceIdx Cat K r (q1.run z) ⟨o.run z, 0, 0, qb.run z⟩ with
  | none => rfl
  | some k =>
      simp only [prefixValP_run Cat K TL hτ code letterP letter_run _ _ _ _ _ _ r y, inProgram_run, hs, hcc, hrv,
        projectFirst_run, Program.comp_run, projectSecond_run, prefixValC_eq]

/-- **The product of the values of a list of decorations** (`Record.decoProd`, at the values of the starts), as a
program from the values of the decorations. -/
def decoProdP {I : Type} {eI : BitEncoding I} (dv : Program I (List VG) eI (listBitEncoding (valB VG)))
    (l : Program I (List ℕ) eI (listBitEncoding NB)) : Program I VG eI (valB VG) :=
  valProdP (mapWithProgram l (getDP (entProgram NB) (inProgram dv) 1))

theorem decoProdP_run {I : Type} {eI : BitEncoding I} (dv : Program I (List VG) eI (listBitEncoding (valB VG)))
    (l : Program I (List ℕ) eI (listBitEncoding NB)) (z : I) (r : Record) (y : List (Fin d))
    (hflat : Cat.flat r.program = flatD wl r.program)
    (hdv : dv.run z = Record.decoVals Cat wl K r TL hτ code y (Record.startValOf Cat K TL hτ code r y)) :
    (decoProdP TL hτ dv l).run z =
      Record.decoProd Cat K r TL hτ code y (Record.startValOf Cat K TL hτ code r y) (l.run z) := by
  unfold decoProdP Record.decoProd
  rw [valProdP_run, mapWithProgram_run]
  congr 1
  apply List.map_congr_left
  intro h _
  simp only [getDP_run, entProgram_run, inProgram_run, hdv, Record.decoVals]
  by_cases hh : h < (Record.plusDecoProgram Cat wl K r).length
  · rw [List.getD_eq_getElem _ _ (by simpa using hh)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using hh)]
    have hl := length_plusDecoProgram Cat wl K r hflat
    unfold Record.decoValD
    rw [List.getD_eq_default _ _ (by omega)]

end Vals

/-! ## The values of the letters of the copies of the strips -/

section StripVal

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (slL : ℕ → Bool) {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

/-- **The value of a letter of the copy of a strip from its site in `D⁺`.** -/
theorem privStripVal_site (r : Record) (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    (hP : (Record.evalWith Cat Ev K starts r).2.tokens.length ≤ (Record.privTags Cat Ev K starts r).length)
    (hQ : (Record.plusD Cat K r).tokens.length ≤ (Record.pubTags Cat K r).length) (off j : ℕ) :
    Record.privStripVal Cat Ev wl K starts slL TL hτ code r y startVal off j =
      match stripSiteT Cat.transLabel slL (Record.privWordTags Cat Ev K starts r) (Record.pubWordTags Cat K r) off with
      | some (o, q) => Record.memberValD Cat K TL hτ code r y q.1 ⟨o, 0, 0, q.2⟩ *
          Record.decoProd Cat K r TL hτ code y startVal (Record.pubCupLetter Cat wl K r q j).2.2
      | none => 1 := by
  rw [stripSiteT_eq Cat Ev K starts slL r hP hQ]
  unfold Record.privStripVal
  cases Record.privStripSite Cat Ev K starts slL r off with
  | none => rfl
  | some e =>
      obtain ⟨a, o, J⟩ := e
      cases J <;> rfl

/-- **The member factor of a strip from its site in `D⁺`.** -/
theorem privStripMember_site (r : Record) (y : List (Fin d))
    (hP : (Record.evalWith Cat Ev K starts r).2.tokens.length ≤ (Record.privTags Cat Ev K starts r).length)
    (hQ : (Record.plusD Cat K r).tokens.length ≤ (Record.pubTags Cat K r).length) (off : ℕ) :
    Record.privStripMember Cat Ev K starts slL TL hτ code r y off =
      match stripSiteT Cat.transLabel slL (Record.privWordTags Cat Ev K starts r) (Record.pubWordTags Cat K r) off with
      | some (o, q) => Record.memberValD Cat K TL hτ code r y q.1 ⟨o, 0, 0, q.2⟩
      | none => 1 := by
  rw [stripSiteT_eq Cat Ev K starts slL r hP hQ]
  unfold Record.privStripMember
  cases Record.privStripSite Cat Ev K starts slL r off with
  | none => rfl
  | some e =>
      obtain ⟨a, o, J⟩ := e
      cases J <;> rfl

end StripVal

section StripValProg

variable {P : PlusData} {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (P.X.letterOf x).val)
  {Z : Type} {eZ : BitEncoding Z} (trL : ℕ) (slLP : Program ℕ Bool NB BB)
  (privWT pubWT : Program Z (List (ℕ × ℕ × CToken × CToken)) eZ (listBitEncoding WTTB))
  (PdP : Program Z DecoProgram eZ decoProgramBits)
  (fc : Program Z (FC G (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) eZ (fcB G (RT.Perms ⋊[actHom hτ.act hτ.mul] G)))
  (dv : Program Z (List (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) eZ
    (listBitEncoding (valB (RT.Perms ⋊[actHom hτ.act hτ.mul] G))))

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- **The value of a letter of the copy of a strip** (`Record.privStripVal`), as a program on the strip and the
letter. -/
def privStripValP (offP jProgram : Program Z ℕ eZ NB) : Program Z VG eZ (valB VG) :=
  let s : Program ((ℕ × (ℕ × Bool)) × Z) (ℕ × (ℕ × Bool)) _ (prodBitEncoding NB PB) := entProgram _
  let o := (projectFirst NB PB).comp s
  let qP := (projectSecond NB PB).comp s
  let lt := pubCupLetterP (inProgram PdP) qP (inProgram jProgram)
  let ds := (projectSecond (prodBitEncoding NB NB) (listBitEncoding NB)).comp ((projectSecond PB _).comp lt)
  optCase (stripSiteP trL slLP privWT pubWT offP) (0, (0, false))
    ((mulFinP (V := VG)).comp ((memberValDP TL hτ letterP letter_run ((projectFirst NB BB).comp qP) o
      ((projectSecond NB BB).comp qP) (inProgram fc)).fanout (decoProdP TL hτ (inProgram dv) ds)))
    (constant _ (valB VG) 1)

theorem privStripValP_run (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
    (starts : ℕ → ℕ → ℕ → Bool) {d : ℕ} (code : RT.Perms ↪ Fin d) (offP jProgram : Program Z ℕ eZ NB) (z : Z) (r : Record)
    (y : List (Fin d)) (hflat : Cat.flat r.program = flatD wl r.program)
    (hPd : PdP.run z = Record.plusDecoProgram Cat wl K r) (hpriv : privWT.run z = Record.privWordTags Cat Ev K starts r)
    (hpub : pubWT.run z = Record.pubWordTags Cat K r) (hfc : fc.run z = Record.fullCtx Cat K TL hτ code r y)
    (hdv : dv.run z = Record.decoVals Cat wl K r TL hτ code y (Record.startValOf Cat K TL hτ code r y))
    (hP : (Record.evalWith Cat Ev K starts r).2.tokens.length ≤ (Record.privTags Cat Ev K starts r).length)
    (hQ : (Record.plusD Cat K r).tokens.length ≤ (Record.pubTags Cat K r).length) :
    (privStripValP TL hτ letterP letter_run Cat.transLabel slLP privWT pubWT PdP fc dv offP jProgram).run z =
      Record.privStripVal Cat Ev wl K starts slLP.run TL hτ code r y (Record.startValOf Cat K TL hτ code r y)
        (offP.run z) (jProgram.run z) := by
  rw [privStripVal_site Cat Ev wl K starts slLP.run TL hτ code r y _ hP hQ, privStripValP, optCase_run,
    stripSiteP_run, hpriv, hpub]
  cases stripSiteT Cat.transLabel slLP.run (Record.privWordTags Cat Ev K starts r) (Record.pubWordTags Cat K r)
      (offP.run z) with
  | none => simp [constant_run]
  | some p =>
      obtain ⟨o, q⟩ := p
      simp only [Program.comp_run, Program.fanout_run, mulFinP_run]
      rw [memberValDP_run Cat K TL hτ code letterP letter_run _ _ _ _ _ r y (by simpa using hfc),
        decoProdP_run Cat wl K TL hτ code _ _ _ r y hflat (by simpa using hdv)]
      simp only [projectFirst_run, projectSecond_run, entProgram_run, Program.comp_run, pubCupLetterP_run, inProgram_run, hPd,
        pubCupLetter_eq]

/-- **The member factor of a strip** (`Record.privStripMember`), as a program on the strip. -/
def privStripMemberP (offP : Program Z ℕ eZ NB) : Program Z VG eZ (valB VG) :=
  let s : Program ((ℕ × (ℕ × Bool)) × Z) (ℕ × (ℕ × Bool)) _ (prodBitEncoding NB PB) := entProgram _
  let qP := (projectSecond NB PB).comp s
  optCase (stripSiteP trL slLP privWT pubWT offP) (0, (0, false))
    (memberValDP TL hτ letterP letter_run ((projectFirst NB BB).comp qP) ((projectFirst NB PB).comp s)
      ((projectSecond NB BB).comp qP) (inProgram fc))
    (constant _ (valB VG) 1)

theorem privStripMemberP_run (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
    (starts : ℕ → ℕ → ℕ → Bool) {d : ℕ} (code : RT.Perms ↪ Fin d) (offP : Program Z ℕ eZ NB) (z : Z) (r : Record)
    (y : List (Fin d)) (hpriv : privWT.run z = Record.privWordTags Cat Ev K starts r)
    (hpub : pubWT.run z = Record.pubWordTags Cat K r) (hfc : fc.run z = Record.fullCtx Cat K TL hτ code r y)
    (hP : (Record.evalWith Cat Ev K starts r).2.tokens.length ≤ (Record.privTags Cat Ev K starts r).length)
    (hQ : (Record.plusD Cat K r).tokens.length ≤ (Record.pubTags Cat K r).length) :
    (privStripMemberP TL hτ letterP letter_run Cat.transLabel slLP privWT pubWT fc offP).run z =
      Record.privStripMember Cat Ev K starts slLP.run TL hτ code r y (offP.run z) := by
  rw [privStripMember_site Cat Ev K starts slLP.run TL hτ code r y hP hQ, privStripMemberP, optCase_run,
    stripSiteP_run, hpriv, hpub]
  cases stripSiteT Cat.transLabel slLP.run (Record.privWordTags Cat Ev K starts r) (Record.pubWordTags Cat K r)
      (offP.run z) with
  | none => simp [constant_run]
  | some p =>
      obtain ⟨o, q⟩ := p
      dsimp only
      rw [memberValDP_run Cat K TL hτ code letterP letter_run _ _ _ _ _ r y (by simpa using hfc)]
      rfl

end StripValProg

end SymPlGH.Paper.Section14Record
