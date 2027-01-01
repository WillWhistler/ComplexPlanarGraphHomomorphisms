module

public import SymPlGH.Paper.Section14PlusC3RotNames
public import SymPlGH.Paper.Section14PlusColourRule3KeyOn
public import SymPlGH.Paper.Section14PlusKeyInnerVals
public import SymPlGH.Paper.Section14PlusC3FrontKinds
public import SymPlGH.Paper.Section14PlusDiscFrontVarsPlus
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesLifts

/-!
# The legs of the cap of the pairing at a key agree, at the closed text of the disc of the root (Lemma 14.52)

At the closed text `t` of the flattened term of a disc `Δ` (the text at which the fold of Lemma 14.36 reads its keys),
at the names of the runs (`plusHiddenName` of `plusDiscTurns`), at a key whose disc is the pairing of a closing
(`plusClose_keyLegsAgree_on`) or of a rotation (`plusRotate_keyLegsAgree_on`), with `Y` of old letters: the part of the
front of the paired disc at the cap has agreeing legs (the hypothesis of `c ≠ 0` of
`plusKeyDiscSum_close_pair_on`, `plusKeyDiscSum_rotate_pair_on`). The cap stands in the flattened term at the position
of the key (`plusPair_compressedSub_expr`); the readers of the cap read its letters (`closeTermE_capKinds`,
`rotTermE_capKinds`); they are off the colour turns, so their letters are linked to variables where every turn letter off
the colour turns is (the conclusion of the second property of the runs); and one start per run gives the two legs of
every letter one name.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The program of the expansion of a record. -/
local notation "𝐰𝐬" r₀ => (concreteCat X).plusProgram (Record.program r₀)
/-- The coordinates of the colour turns of the flattened term of `Δ` over the program of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ((concreteCat X).plusProgram (Record.program r₀)) (flatten (concreteCat X) (Record.program r₀) (Δ.term (𝐊 r₀)))
/-- The names of the runs at a closed text. -/
local notation "𝐡𝐢" => plusHiddenName (𝐰𝐬 r₀) t.hE (plusDiscTurns (𝐰𝐬 r₀) t.hE)

/-! ## Generic facts -/

/-- **The kind indices at coordinates whose readers are the letters of a front at their lifts are those letters.** -/
theorem frontKinds_kindIdx_plus {E : Expr (𝐔).signature [] []} (ρ : 𝐇) :
    ∀ (ls : List (Fin (𝐔).letters)) (fv : List ℕ), FrontKinds (𝐓𝐋𝐔) E 1 ρ ls fv →
      ∀ i (hi : i < ls.length), (Expr.kindIdx E).getD (fv.getD i 0) 0 = (ls[i]).succ
  | [], _, _, i, hi => absurd hi (by simp)
  | b :: w, fv, ⟨_, hk, hrest⟩, i, hi => by
      rcases i with _ | i
      · obtain ⟨a, ρ', hki, hx⟩ := kindIdx_of_kindAt_reader (𝐓𝐋𝐔) 1 E _ _ hk
        have hab : b = a := plusLifted_lo_letter_eq X hx
        rw [hki, hab]
        rfl
      · have ih := frontKinds_kindIdx_plus ρ w fv.tail hrest i (by simp at hi; omega)
        have e : fv.getD (i + 1) 0 = fv.tail.getD i 0 := by cases fv <;> simp
        rw [e]
        simpa only [List.getElem_cons_succ] using ih

/-- **The part of the pairing stands at the position of the pairing followed by `compR`, `tens_r`, `tens_l`** in the
flattened term. -/
theorem plusPair_compressedSub_expr (r₀ : Record)
    {tR : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {p : List Step}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hsub : tR.sub p = some ((Disc.pairing da Lw Y Rw pp).term (plusKinds (concreteCat X) r₀.program))) :
    compressedSub (flatten (concreteCat X) r₀.program tR) (p ++ [Step.compR, Step.tens_r, Step.tens_l]) =
      some pp.expr := by
  rw [compressedSub_append _ (compressedSub_flatten hsub)]
  simp only [Disc.term, flatten, compressedSub]

/-- **The coordinates of the readers of the pairing of a rotation are reader slots of its expansion.** -/
theorem rotCoords_mem_readSlots : ∀ (Y : Word), ∀ j ∈ rotCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Y, j ∈ readSlots (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Y)
  | [], j, hj => by cases hj
  | [x], j, hj => by
      change j ∈ readSlots (readCap 𝐥𝐨 (letterCapOf 𝐥𝐨 (𝐡𝐝)) [x])
      rw [readSlots_readCap_of (readSlots_letterCapOf 𝐥𝐨 (𝐡𝐝))]
      simpa [rotCoords] using hj
  | x :: y :: Y, j, hj => by
      have ih := rotCoords_mem_readSlots (y :: Y)
      simp only [rotCoords, pairFront, List.mem_append] at hj
      simp only [rotCapE, readSlots, readSlots_castSource, List.mem_append, List.mem_map]
      rcases hj with hj | hj | hj
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hj)
        exact .inr ⟨r, ih r hr, rfl⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hj
        refine .inl ⟨_, .inr ⟨_, .inl ⟨s + 1, ?_, rfl⟩, rfl⟩, ?_⟩
        · rw [readSlots_readCap_of (readSlots_letterCapOf 𝐥𝐨 (𝐡𝐝))]
          exact List.mem_map.mpr ⟨s, hs, rfl⟩
        · omega
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hj)
        exact .inr ⟨r, ih r hr, rfl⟩

variable {words : List GroupWordNode}

/-! ## At the pairing of a closing -/

set_option maxHeartbeats 16000000 in
/-- **The legs of the cap of the pairing of a closing at a key agree** (Lemma 14.52, the hypothesis of `c ≠ 0` of
`plusKeyDiscSum_close_pair_on`), at the closed text of the flattened term of a disc `Δ` having the key at its position, at
the names of the runs: when the fronts of the key and of its paired disc are read at the coordinates `fvp` of their
positions, the coordinates of the paired disc being a prefix of those of the pairing with the readers of the cap inserted,
one start per run holds and every turn letter off the colour turns is linked to a variable. -/
theorem plusClose_keyLegsAgree_on {r₀ : Record}
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {t : ClosedTextOn X (𝐰𝐬 r₀) (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))} {k : PlusDiscKey X}
    (hsub : (Δ.term (𝐊 r₀)).sub k.2.1 = some (k.1.term (𝐊 r₀)))
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (𝐡𝐢) k) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hv : k.1.Valid (𝐊 r₀))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))} {qp : ℕ × Bool}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hpp : pp.expr = .cap qp) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames)
    (hex' : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (𝐡𝐢) (da, k.2.1 ++ [Step.compL], k.2.2))
    (z : t.Tuple) (nums nums' : ℕ → ∀ a, Fin ((𝐫𝐝) a)) (fvp : List Step → List ℕ)
    (hR : TSelReadAt (valsAt t.E (plusRootLab (𝐰𝐬 r₀) t.hE (𝐡𝐢) z)) (frontOfNums hex.choose.v nums) (fvp k.2.1))
    (hR' : TSelReadAt (valsAt t.E (plusRootLab (𝐰𝐬 r₀) t.hE (𝐡𝐢) z)) (frontOfNums hex'.choose.v nums')
      (fvp (k.2.1 ++ [Step.compL])))
    (hlook : ∀ {u : List (Fin (𝐔).letters)}
      (eD : Expr (𝐔).signature u
          (Lw.map 𝐥𝐨 ++ ((WordNode.dualWord (portWordAt (𝐰𝐬 r₀) qp) ++ portWordAt (𝐰𝐬 r₀) qp).map 𝐥𝐨 ++ Rw.map 𝐥𝐨)))
      (pD : List ℕ),
      CExpr.expandVars (𝐗) (𝐰𝐬 r₀) (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨u, _, eD⟩, pD) →
        ∃ m, fvp (k.2.1 ++ [Step.compL]) = (pairFront (Lw.map 𝐥𝐨).length (fvp k.2.1)
          (closeCoords (𝐔) 𝐥𝐨 (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (𝐰𝐬 r₀) qp) eD hex.choose.o)).take m)
    (hone : PlusOneStart X (𝐰𝐬 r₀) (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))))
    (hP2 : ∀ x₁ m, (x₁, m) ∈ turnLetters (𝐗) (𝐰𝐬 r₀) (𝐜𝐮) plusTabTurns
        (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) 0 0 →
      ¬ ColourTurnC (𝐂) r₀.program (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) x₁ →
        VarLinked (P := plusDataAt X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
          (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) x₁)
    {S : CouponSignature (𝐔).letters}
    {mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim (S.output k)) (WordIdx (𝐓𝐋𝐔).dim (S.input k)) (routeLetters X).K.K}
    {A : 𝐇 → Matrix (𝐃).Reg (𝐃).Reg (routeLetters X).K.K} {M : MoritaLines (𝐃) (𝐥𝐰)}
    (K : LoopCaps (𝐃) (𝐥𝐰) (𝐓𝐋𝐔) S mat A) (ρ l : 𝐇) (cb : Fin M.blocks) :
    LegsAgree K ρ ((portWordAt (𝐰𝐬 r₀) qp).map 𝐥𝐨).reverse ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
      (((frontOfNums hex'.choose.v nums').drop (Lw.map 𝐥𝐨).length).take
        ((WordNode.dualWord (portWordAt (𝐰𝐬 r₀) qp) ++ portWordAt (𝐰𝐬 r₀) qp).map 𝐥𝐨).length) l) cb := by
  obtain ⟨u, eD, pD, hD, hE, hfree, -⟩ :=
    plusKey_close_colourFree_on X (𝐡𝐢) h hdk hv hk hpp hold hex.choose hex.choose_spec
  obtain ⟨m, hm⟩ := hlook eD pD hD
  have hsp := hex.choose_spec
  have hsp' := hex'.choose_spec
  generalize hex.choose = d at *
  generalize hex'.choose = d' at *
  obtain ⟨du, dv, de, dps, dW, dob, dlab⟩ := d
  obtain ⟨du', dv', de', dps', dW', dob', dlab'⟩ := d'
  dsimp only at hfree hR hR' hm hsp hsp' ⊢
  have h1 := congrArg Sigma.fst hE
  simp only at h1
  subst h1
  obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.mp hE
  have h2' := eq_of_heq h2
  have h3 := congrArg Sigma.fst h2'
  simp only at h3
  subst h3
  obtain ⟨-, h4⟩ := Sigma.mk.inj_iff.mp h2'
  have h4' := eq_of_heq h4
  subst h4'
  have hsubA : subAt (closeTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (𝐰𝐬 r₀) qp) eD) dlab
      [Step.compL] = some ⟨_, _, eD, fun z => (dlab z).2.1⟩ :=
    subAt_nil (Z := t.Tuple) eD (fun z => (dlab z).2.1)
  have hin := DiscAt.of_subAt (𝐓𝐋𝐔).σ [Step.compL] _ dlab (leftLift (𝐓𝐋𝐔).σ dW 1) eD _ hsubA
  have htr := DiscAt.trans hin hsp.2
  obtain ⟨hs, -, -, -⟩ := DiscAt.unique htr hsp'.2
  have g1 := congrArg Sigma.fst hs
  simp only at g1
  subst g1
  obtain ⟨-, g2⟩ := Sigma.mk.inj_iff.mp hs
  have g2' := eq_of_heq g2
  have g3 := congrArg Sigma.fst g2'
  simp only at g3
  subst g3
  -- the data of the pairing at the text
  have hdl : (WordNode.dualWord (portWordAt (𝐰𝐬 r₀) qp)).length = (portWordAt (𝐰𝐬 r₀) qp).length := by simp [WordNode.dualWord]
  rw [hm] at hR'
  have hfr : (Lw.map 𝐥𝐨).length ≤ (fvp k.2.1).length := by
    have e1 := hR.length_eq
    have e2 := congrArg List.length (frontOfNums_letters (Lw.map 𝐥𝐨 ++ ([] ++ Rw.map 𝐥𝐨)) nums)
    simp only [TSel.letters, List.length_map] at e2
    rw [← e1, e2]
    simp
  have htw : (Lw.map 𝐥𝐨).length + ((WordNode.dualWord (portWordAt (𝐰𝐬 r₀) qp) ++ (portWordAt (𝐰𝐬 r₀) qp)).map 𝐥𝐨).length ≤
      (frontOfNums (Lw.map 𝐥𝐨 ++ ((WordNode.dualWord (portWordAt (𝐰𝐬 r₀) qp) ++ (portWordAt (𝐰𝐬 r₀) qp)).map 𝐥𝐨 ++ Rw.map 𝐥𝐨)) nums').length := by
    have e2 := congrArg List.length (frontOfNums_letters (Lw.map 𝐥𝐨 ++ ((WordNode.dualWord (portWordAt (𝐰𝐬 r₀) qp) ++ (portWordAt (𝐰𝐬 r₀) qp)).map 𝐥𝐨 ++
      Rw.map 𝐥𝐨)) nums')
    simp only [TSel.letters, List.length_map] at e2
    rw [e2]
    simp only [List.length_append, List.length_map]
    omega
  have hks := hsp.2.kindShift (TL := 𝐓𝐋𝐔)
  have hkf := closeTermE_capKinds (𝐔) 𝐥𝐨 (𝐡𝐝) (𝐓𝐋𝐔) t.E 1 (leftLift (𝐓𝐋𝐔).σ dW 1) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (𝐰𝐬 r₀) qp) eD
    dob hks
  have hkind := frontKinds_kindIdx_plus X _ _ _ hkf
  have hsub' : (Δ.term (𝐊 r₀)).sub k.2.1 = some ((Disc.pairing da Lw Y Rw pp).term (𝐊 r₀)) := by
    rw [hsub, hk]
  have hp : compressedSub (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) (k.2.1 ++ [Step.compR, Step.tens_r, Step.tens_l]) = some (.cap qp) := by
    rw [plusPair_compressedSub_expr X r₀ hsub', hpp]
  have hoff : offAt t.E (k.2.1 ++ [Step.compR, Step.tens_r, Step.tens_l]) =
      Expr.arity eD + Expr.arity (leafIdent (𝐔).signature (Lw.map 𝐥𝐨)) + 3 + dob :=
    plusClose_offAt_cap X (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (𝐰𝐬 r₀) qp) eD hsp.2
  refine plusClose_legsAgree_of_chains_on X z K ρ l cb (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) qp eD dob _ (fvp k.2.1) m hR'
    hfr htw hkind hone hp hoff fun j hj => ?_
  -- the letter of the cap carrying the legs of the letter `j` is off the colour turns
  obtain ⟨hm1, -, hu, -⟩ := plusCap_turn_pair X (hE := t.hE) hp hj
  have hnc : ¬ ColourTurnC (𝐂) r₀.program (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
      (compressedBase (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) (k.2.1 ++ [Step.compR, Step.tens_r, Step.tens_l]) 0, (portWordAt (𝐰𝐬 r₀) qp).length - 1 - j) := by
    intro hc
    have h1 : (𝐜𝐪 r₀) (offAt t.E (k.2.1 ++ [Step.compR, Step.tens_r, Step.tens_l]) + (3 * j + 3)) = true :=
      decide_eq_true ⟨_, _, hu, hc, hm1⟩
    have hmem : (3 * j + 3) + 1 + (1 + Expr.arity (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))) ∈
        readSlots (Expr.tensor (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))
          (Expr.tensor (readCap 𝐥𝐨 (letterCapOf 𝐥𝐨 (𝐡𝐝)) (portWordAt (𝐰𝐬 r₀) qp)) (leafIdent (𝐔).signature (Rw.map 𝐥𝐨)))) := by
      simp only [readSlots, List.mem_append, List.mem_map]
      refine .inr ⟨(3 * j + 3) + 1, .inl ⟨3 * j + 3, ?_, rfl⟩, rfl⟩
      rw [readSlots_readCap_of (readSlots_letterCapOf 𝐥𝐨 (𝐡𝐝))]
      exact List.mem_map.mpr ⟨3 * j + 2, List.mem_of_getElem? (readsSlots_getElem? _ j (by simp [hdl]; omega)), rfl⟩
    have h2 : (𝐜𝐪 r₀) ((3 * j + 3) + 1 + (1 + Expr.arity (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))) +
        (1 + Expr.arity eD) + dob) = false := hfree _ hmem
    rw [show (3 * j + 3) + 1 + (1 + Expr.arity (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))) + (1 + Expr.arity eD) + dob =
      offAt t.E (k.2.1 ++ [Step.compR, Step.tens_r, Step.tens_l]) + (3 * j + 3) by rw [hoff]; omega] at h2
    rw [h2] at h1
    cases h1
  obtain ⟨x₀, v, hv0, hl⟩ := hP2 _ _ hu hnc
  obtain ⟨s, hs⟩ := stepLinked_letterChain (P := plusDataAt X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
    (plusPasses (𝐰𝐬 r₀)) (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) hl
  exact ⟨x₀, v, s, hv0, hs⟩

/-! ## At the pairing of a rotation -/

set_option maxHeartbeats 16000000 in
/-- **The legs of the cap of the pairing of a rotation at a key agree** (Lemma 14.52, the hypothesis of `c ≠ 0` of
`plusKeyDiscSum_rotate_pair_on`), at the closed text of the flattened term of a disc `Δ` having the key at its position,
at the names of the runs: as `plusClose_keyLegsAgree_on`, the pairing being the cap of the leaf ports of the listed
string `Yr`. -/
theorem plusRotate_keyLegsAgree_on {r₀ : Record}
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {t : ClosedTextOn X (𝐰𝐬 r₀) (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))} {k : PlusDiscKey X}
    (hsub : (Δ.term (𝐊 r₀)).sub k.2.1 = some (k.1.term (𝐊 r₀)))
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (𝐡𝐢) k) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hv : k.1.Valid (𝐊 r₀))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw Yr : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hk : k.1 = .pairing da Lw Y Rw pp)
    (hpp : pp.expr = (concreteCat X).capPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program Yr))
    (hYr : (concreteCat X).Listed Yr) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames)
    (hex' : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (𝐡𝐢) (da, k.2.1 ++ [Step.compL], k.2.2))
    (z : t.Tuple) (nums nums' : ℕ → ∀ a, Fin ((𝐫𝐝) a)) (fvp : List Step → List ℕ)
    (hR : TSelReadAt (valsAt t.E (plusRootLab (𝐰𝐬 r₀) t.hE (𝐡𝐢) z)) (frontOfNums hex.choose.v nums) (fvp k.2.1))
    (hR' : TSelReadAt (valsAt t.E (plusRootLab (𝐰𝐬 r₀) t.hE (𝐡𝐢) z)) (frontOfNums hex'.choose.v nums')
      (fvp (k.2.1 ++ [Step.compL])))
    (hlook : ∀ {u : List (Fin (𝐔).letters)}
      (eD : Expr (𝐔).signature u (Lw.map 𝐥𝐨 ++ (rotWord (𝐔) 𝐥𝐨 Yr ++ Rw.map 𝐥𝐨))) (pD : List ℕ),
      CExpr.expandVars (𝐗) (𝐰𝐬 r₀) (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨u, _, eD⟩, pD) →
        ∃ m, fvp (k.2.1 ++ [Step.compL]) = (pairFront (Lw.map 𝐥𝐨).length (fvp k.2.1)
          (rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD hex.choose.o)).take m)
    (hone : PlusOneStart X (𝐰𝐬 r₀) (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))))
    (hP2 : ∀ x₁ m, (x₁, m) ∈ turnLetters (𝐗) (𝐰𝐬 r₀) (𝐜𝐮) plusTabTurns
        (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) 0 0 →
      ¬ ColourTurnC (𝐂) r₀.program (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) x₁ →
        VarLinked (P := plusDataAt X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
          (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) x₁)
    {S : CouponSignature (𝐔).letters}
    {mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim (S.output k)) (WordIdx (𝐓𝐋𝐔).dim (S.input k)) (routeLetters X).K.K}
    {A : 𝐇 → Matrix (𝐃).Reg (𝐃).Reg (routeLetters X).K.K} {M : MoritaLines (𝐃) (𝐥𝐰)}
    (K : LoopCaps (𝐃) (𝐥𝐰) (𝐓𝐋𝐔) S mat A) (ρ l : 𝐇) (cb : Fin M.blocks) :
    LegsAgree K ρ (Yr.map 𝐥𝐨).reverse ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
      (((frontOfNums hex'.choose.v nums').drop (Lw.map 𝐥𝐨).length).take (rotWord (𝐔) 𝐥𝐨 Yr).length) l) cb := by
  obtain ⟨u, eD, pD, hD, hE, hfree, -⟩ :=
    plusKey_rotate_colourFree_on X (𝐡𝐢) h hdk hv hk hpp hYr hold hex.choose hex.choose_spec
  obtain ⟨m, hm⟩ := hlook eD pD hD
  have hsp := hex.choose_spec
  have hsp' := hex'.choose_spec
  generalize hex.choose = d at *
  generalize hex'.choose = d' at *
  obtain ⟨du, dv, de, dps, dW, dob, dlab⟩ := d
  obtain ⟨du', dv', de', dps', dW', dob', dlab'⟩ := d'
  dsimp only at hfree hR hR' hm hsp hsp' ⊢
  have h1 := congrArg Sigma.fst hE
  simp only at h1
  subst h1
  obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.mp hE
  have h2' := eq_of_heq h2
  have h3 := congrArg Sigma.fst h2'
  simp only at h3
  subst h3
  obtain ⟨-, h4⟩ := Sigma.mk.inj_iff.mp h2'
  have h4' := eq_of_heq h4
  subst h4'
  have hsubA : subAt (rotTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD) dlab
      [Step.compL] = some ⟨_, _, eD, fun z => (dlab z).2.1⟩ :=
    subAt_nil (Z := t.Tuple) eD (fun z => (dlab z).2.1)
  have hin := DiscAt.of_subAt (𝐓𝐋𝐔).σ [Step.compL] _ dlab (leftLift (𝐓𝐋𝐔).σ dW 1) eD _ hsubA
  have htr := DiscAt.trans hin hsp.2
  obtain ⟨hs, -, -, -⟩ := DiscAt.unique htr hsp'.2
  have g1 := congrArg Sigma.fst hs
  simp only at g1
  subst g1
  obtain ⟨-, g2⟩ := Sigma.mk.inj_iff.mp hs
  have g2' := eq_of_heq g2
  have g3 := congrArg Sigma.fst g2'
  simp only at g3
  subst g3
  rw [hm] at hR'
  have hfr : (Lw.map 𝐥𝐨).length ≤ (fvp k.2.1).length := by
    have e1 := hR.length_eq
    have e2 := congrArg List.length (frontOfNums_letters (Lw.map 𝐥𝐨 ++ ([] ++ Rw.map 𝐥𝐨)) nums)
    simp only [TSel.letters, List.length_map] at e2
    rw [← e1, e2]
    simp
  have htw : (Lw.map 𝐥𝐨).length + (rotWord (𝐔) 𝐥𝐨 Yr).length ≤
      (frontOfNums (Lw.map 𝐥𝐨 ++ (rotWord (𝐔) 𝐥𝐨 Yr ++ Rw.map 𝐥𝐨)) nums').length := by
    have e2 := congrArg List.length (frontOfNums_letters (Lw.map 𝐥𝐨 ++ (rotWord (𝐔) 𝐥𝐨 Yr ++ Rw.map 𝐥𝐨)) nums')
    simp only [TSel.letters, List.length_map] at e2
    rw [e2]
    simp only [List.length_append, List.length_map]
    omega
  have hσ : ∀ a : Letter, (𝐓𝐋𝐔).σ (𝐥𝐨 (a.1, !a.2)) = ((𝐓𝐋𝐔).σ (𝐥𝐨 a))⁻¹ :=
    fun a => plusWord_hmate X (routeTyping X) (concExtra X) a
  have hperm : ∀ (x : Letter) (ρ : 𝐇), leftLift (𝐓𝐋𝐔).σ ((WordNode.dualWord [x] ++ [x]).map 𝐥𝐨) ρ = ρ :=
    fun x ρ => leftLift_dualWord_append (𝐓𝐋𝐔).σ 𝐥𝐨 hσ [x] ρ
  have hks := hsp.2.kindShift (TL := 𝐓𝐋𝐔)
  have hkf := rotTermE_capKinds (𝐔) 𝐥𝐨 (𝐡𝐝) (𝐓𝐋𝐔) hperm t.E 1 (leftLift (𝐓𝐋𝐔).σ dW 1) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨)
    Yr eD dob hks
  have hkind := frontKinds_kindIdx_plus X _ _ _ hkf
  have hsub' : (Δ.term (𝐊 r₀)).sub k.2.1 = some ((Disc.pairing da Lw Y Rw pp).term (𝐊 r₀)) := by
    rw [hsub, hk]
  have hp : compressedSub (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
      (k.2.1 ++ [Step.compR, Step.tens_r, Step.tens_l]) =
        some ((concreteCat X).capPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program Yr)) := by
    rw [plusPair_compressedSub_expr X r₀ hsub', hpp]
  have hword : ∀ x ∈ Yr, portWordAt (𝐰𝐬 r₀) ((𝐂).leafAddr r₀.program x, false) = [x] := by
    intro x hx
    simp [portWordAt, (concreteCat X).word_leafAddr r₀.program x (hYr x hx)]
  have hoff : ∀ j < Yr.length, offAt t.E ((k.2.1 ++ [Step.compR, Step.tens_r, Step.tens_l]) ++ rotCapPath Yr j) =
      Expr.arity eD + Expr.arity (leafIdent (𝐔).signature (Lw.map 𝐥𝐨)) + 3 + dob +
        offAt (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Yr) (rotCapPath Yr j) := by
    intro j _
    have hq : offAt t.E (k.2.1 ++ ([Step.compR, Step.tens_r, Step.tens_l] ++ rotCapPath Yr j)) =
        dob + offAt (rotTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD)
          ([Step.compR, Step.tens_r, Step.tens_l] ++ rotCapPath Yr j) := (hsp.2.offAt_append _).1
    have e : offAt (rotTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD)
        ([Step.compR, Step.tens_r, Step.tens_l] ++ rotCapPath Yr j) =
          1 + Expr.arity eD + (1 + Expr.arity (leafIdent (𝐔).signature (Lw.map 𝐥𝐨)) +
            (1 + offAt (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Yr) (rotCapPath Yr j))) := rfl
    rw [List.append_assoc, hq, e]
    omega
  refine plusRotate_legsAgree_of_chains_on X z K ρ l cb (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD dob _ (fvp k.2.1) m hR'
    hfr htw hkind hone r₀.program hword hp hoff fun j hj => ?_
  have hcap := (compressedSub_append _ hp).trans (capPorts_rotCapPath X r₀.program Yr j hj)
  have hw := hword _ (List.getElem_mem hj)
  have hk1 : 0 < (portWordAt (𝐰𝐬 r₀) ((𝐂).leafAddr r₀.program (Yr[j]), false)).length := by rw [hw]; simp
  obtain ⟨hm1, -, hu, -⟩ := plusCap_turn_pair X (hE := t.hE) hcap hk1
  rw [hw] at hu
  simp only [List.length_singleton, Nat.sub_self, Nat.add_zero] at hu hm1
  have hnc : ¬ ColourTurnC (𝐂) r₀.program (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
      (compressedBase (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
        ((k.2.1 ++ [Step.compR, Step.tens_r, Step.tens_l]) ++ rotCapPath Yr j) 0, 0) := by
    intro hc
    have h1 : (𝐜𝐪 r₀) (offAt t.E ((k.2.1 ++ [Step.compR, Step.tens_r, Step.tens_l]) ++ rotCapPath Yr j) +
        (3 * 0 + 3)) = true := decide_eq_true ⟨_, _, hu, hc, hm1⟩
    obtain ⟨hc1, -⟩ := rotCoords_legs (𝐔) 𝐥𝐨 (𝐡𝐝) Yr j hj
    have hrs := rotCoords_mem_readSlots X Yr _ (List.mem_of_getElem? hc1)
    have hmem : (offAt (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Yr) (rotCapPath Yr j) + 3) + 1 +
        (1 + Expr.arity (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))) ∈
        readSlots (Expr.tensor (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))
          (Expr.tensor (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Yr) (leafIdent (𝐔).signature (Rw.map 𝐥𝐨)))) := by
      simp only [readSlots, List.mem_append, List.mem_map]
      exact .inr ⟨_, .inl ⟨_, hrs, rfl⟩, rfl⟩
    have h2 : (𝐜𝐪 r₀) ((offAt (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Yr) (rotCapPath Yr j) + 3) + 1 +
        (1 + Expr.arity (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))) + (1 + Expr.arity eD) + dob) = false := hfree _ hmem
    rw [show (offAt (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Yr) (rotCapPath Yr j) + 3) + 1 +
        (1 + Expr.arity (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))) + (1 + Expr.arity eD) + dob =
      offAt t.E ((k.2.1 ++ [Step.compR, Step.tens_r, Step.tens_l]) ++ rotCapPath Yr j) + (3 * 0 + 3) by
        rw [hoff j hj]; omega] at h2
    rw [h2] at h1
    cases h1
  obtain ⟨x₀, v, hv0, hl⟩ := hP2 _ _ hu hnc
  obtain ⟨s, hs⟩ := stepLinked_letterChain (P := plusDataAt X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
    (plusPasses (𝐰𝐬 r₀)) (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) hl
  exact ⟨x₀, v, s, hv0, hs⟩

end SymPlGH.Paper.Section14Record
