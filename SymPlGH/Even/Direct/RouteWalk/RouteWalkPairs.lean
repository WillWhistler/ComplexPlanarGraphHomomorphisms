module

public import SymPlGH.Even.Direct.TD.TDWalkPairs
public import SymPlGH.Even.Direct.Route.RouteOracleListGroup
public import SymPlGH.Even.Direct.TD.TDRouteLifts

/-!
# The invariants of the walk at the root of the route

See Lemmas 14.36 and 14.37, at the typed datum of the route (Lemma 13.27: the stored lists are the pairs
`(g, t_f)`; Lemmas 14.36 and 14.37).

The walk at the lifts keeps its input terms keyed (`keyedAt_outOL_td`) when, at its frames, the pairs of the
occurrence variables lie in the subgroup `Γ` and the oracle values of the read cups are keyed at the left lifts of
their outputs. Both hold at the root of the route:

* the pair of an occurrence variable is the leaf of the variable at the lifts (`occPairsIn_of_occLifts`), a stored list
  of the text on its domain (`occPairsIn_textListGroup`, from `liftLeaf_mem_textListGroup`);
* the typed oracle reads every word node at the lifts of its turn coordinates (`wordNodesFit_nodeSlotLifts`), which at a
  read cup run along the letters of its value from the left lift of its output (`RouteNodeLifts`); typed there
  (`TypedRefsL`), the value is keyed at that lift (`wordNodesFit_cupsKeyed`, from `keyedAt_typedSelL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The pairs of the occurrence variables -/

section Occ

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (inProgram outP : CExpr R₀.signature → H)
  {φ : H →* MulAut RT.Perms} (Γ : Subgroup (RT.Perms ⋊[φ] H))
  (hin : ∀ k, inProgram (.occ k) = wordPerm T.σ (R₀.signature.input k))
  (hout : ∀ k, outP (.occ k) = wordPerm T.σ (R₀.signature.output k))

include hin hout in
/-- **The pairs of the occurrence variables lie in the subgroup when the leaves of the variables at the lifts do**: at
every variable whose entry of the occurrences at the lifts is an occurrence, the label decoded from the tuple with the
twist of the occurrence at its right lift. -/
theorem occPairsIn_of_occLifts : ∀ (c : CExpr R₀.signature) (y : List (Fin d)) (ρ : H),
    (∀ (j : ℕ) (k : Fin R₀.signature.coupons) (ρ' : H), (CExpr.occLifts outP ρ c)[j]? = some (some (k, ρ')) →
      (⟨((y[j]?).bind (Expr.decodePerm code)).getD 1,
        nodeTwist T.σ (R₀.signature.input k) (R₀.signature.output k) ρ'⟩ : RT.Perms ⋊[φ] H) ∈ Γ) →
      OccPairsIn code inProgram outP Γ c y ρ
  | .occ k, y, ρ, h => by
      have h₀ := h 0 k ρ rfl
      change (⟨((y.head?).bind (Expr.decodePerm code)).getD 1, permTwist (inProgram (.occ k)) (outP (.occ k)) ρ⟩ :
        RT.Perms ⋊[φ] H) ∈ Γ
      rw [hin, hout, permTwist_wordPerm]
      cases y <;> simpa using h₀
  | .comp f g, y, ρ, h => by
      have hn : nVars f = (CExpr.occLifts outP ρ f).length := (CExpr.length_occLifts outP ρ f).symm
      refine ⟨occPairsIn_of_occLifts f _ ρ fun j k ρ' hj => ?_, occPairsIn_of_occLifts g _ ρ fun j k ρ' hj => ?_⟩
      · have hlt : j < (CExpr.occLifts outP ρ f).length := (List.getElem?_eq_some_iff.mp hj).1
        have e := h j k ρ' (by simp only [CExpr.occLifts]; rw [List.getElem?_append_left hlt, hj])
        rwa [List.getElem?_take_of_lt (by omega)]
      · have e := h (nVars f + j) k ρ' (by
          simp only [CExpr.occLifts]; rw [hn, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hj])
        rwa [List.getElem?_drop]
  | .tensor f g, y, ρ, h => by
      have hn : nVars f = (CExpr.occLifts outP ((outP g)⁻¹ * ρ) f).length :=
        (CExpr.length_occLifts outP _ f).symm
      refine ⟨occPairsIn_of_occLifts f _ _ fun j k ρ' hj => ?_, occPairsIn_of_occLifts g _ ρ fun j k ρ' hj => ?_⟩
      · have hlt : j < (CExpr.occLifts outP ((outP g)⁻¹ * ρ) f).length := (List.getElem?_eq_some_iff.mp hj).1
        have e := h j k ρ' (by simp only [CExpr.occLifts]; rw [List.getElem?_append_left hlt]; exact hj)
        rwa [List.getElem?_take_of_lt (by omega)]
      · have e := h (nVars f + j) k ρ' (by
          simp only [CExpr.occLifts]; rw [hn, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hj])
        rwa [List.getElem?_drop]
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial
  | .table _ _ _, _, _, _ => trivial
  | .identity _, _, _, _ => trivial
  | .cup _, _, _, _ => trivial
  | .cap _, _, _, _ => trivial

end Occ

section Text

attribute [local instance] Classical.propDecidable

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature) (ws : WordProgram)
  {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
  {laws : R'.Laws} (M : MoritaLines R' laws)
  (mat : ∀ k, Matrix (WordIdx T.dim (R.signature.output k)) (WordIdx T.dim (R.signature.input k)) L.K)
  (A : H → Matrix R'.Reg R'.Reg L.K) (readers : Fin R.letters → ℕ)
  (hreaders : ∀ l a, R'.readerCount (T.lo l a) = readers a)
  {q : ℕ} (hq : R'.slotWidth ≤ q) (Φ : Finset R'.sorts) (τ : H → Equiv.Perm (Σ s, Fin (R'.slots s)))
  (π : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → Equiv.Perm R'.sorts)
  (hτπ : ∀ f x, (τ (occTwist T X ws (EvenProg.outPC T X ws) hE M f) x).1 = π f x.1) (hπ : ∀ f s, π f s ∈ Φ ↔ s ∈ Φ)
  (hΦ : ∀ r, R'.letterSort (T.rdLetter e (CExpr.selectOf X ws hE) r) ∈ Φ) (words : List GroupWordNode)
  {d : ℕ} (code : R'.Perms ↪ Fin d) {act : H → R'.Perms → R'.Perms}
  (hact : ∀ t g, τ t * R'.slotSigma g = R'.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)

/-- **On the domain of the text the pairs of the occurrence variables of the root lie in the subgroup generated by the
stored lists** (Lemma 14.36): the leaf of every occurrence variable at the lifts is a stored list of the text. -/
theorem occPairsIn_textListGroup [R'.PrincipalReaders]
    (t : Fin (∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j) → Fin q)
    (ht : T.TextDomain laws hq e (CExpr.selectOf X ws hE) Φ τ (occTwist T X ws (EvenProg.outPC T X ws) hE M) π hτπ hπ
      (occPermitted T X ws (EvenProg.outPC T X ws) hE M mat A readers hreaders) hΦ words t)
    (z : Fin ps.length → Fin d)
    (hz : SymPlGH.Evaluation.Summation.Decodes (T.textWidth laws hq e (CExpr.selectOf X ws hE))
      (fun j => (RecordCodeLegs.ofSlots R' hq laws).kindBlocks code
        (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex) z t) :
    OccPairsIn code (EvenProg.inPC T X ws) (EvenProg.outPC T X ws)
      (textListGroup T X ws (EvenProg.outPC T X ws) hE M mat A readers hreaders τ hact hmul) c (List.ofFn z) 1 := by
  refine occPairsIn_of_occLifts T code _ _ _ (fun _ => rfl) (fun _ => rfl) c _ 1 fun j k ρ' hj => ?_
  have h := liftLeaf_mem_textListGroup T X ws (EvenProg.outPC T X ws)
    (fun g _ _ hg => outPC_expandVars T X ws g hg) hE M mat A readers hreaders hq Φ τ π hτπ hπ hΦ words code hact
    hmul t ht z hz j
  simp only [liftLeaf, hj] at h
  exact h

end Text

/-! ## The read cups at the root -/

section Cups

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ)

variable (T) in
/-- **The typed oracle reads every word node at the lifts of its turn coordinates**: at the positions of the word
nodes of an expression in a list of lifts, and below a bound on the offsets. -/
theorem wordNodesFit_nodeSlotLifts (lifts : List (List H)) (N : ℕ) : ∀ (c : CExpr R₀.signature) (ρ : H) (off : ℕ),
    (∀ k < nWord c, lifts.getD (off + k) [] = (slotLiftsC T X ws wp (EvenProg.outPC T X ws) ρ c).getD k []) →
      off + nWord c ≤ N →
        WordNodesFit T X ws (fun ρ J o => lifts.getD o [] = nodeSlotLifts T X ws wp ρ J ∧ o < N) ρ c off
  | .table _ _ _, ρ, off, hl, hN => ⟨by simpa [slotLiftsC] using hl 0 (by simp [nWord]), by simp [nWord] at hN; omega⟩
  | .identity _, ρ, off, hl, hN =>
      ⟨by simpa [slotLiftsC] using hl 0 (by simp [nWord]), by simp [nWord] at hN; omega⟩
  | .cup _, ρ, off, hl, hN => ⟨by simpa [slotLiftsC] using hl 0 (by simp [nWord]), by simp [nWord] at hN; omega⟩
  | .cap _, ρ, off, hl, hN => ⟨by simpa [slotLiftsC] using hl 0 (by simp [nWord]), by simp [nWord] at hN; omega⟩
  | .occ _, _, _, _, _ => trivial
  | .read _, _, _, _, _ => trivial
  | .select _, _, _, _, _ => trivial
  | .comp f g, ρ, off, hl, hN => by
      have hN' : off + (nWord f + nWord g) ≤ N := hN
      refine ⟨wordNodesFit_nodeSlotLifts lifts N f ρ off (fun k hk => ?_) (by omega),
        wordNodesFit_nodeSlotLifts lifts N g ρ (off + nWord f) (fun k hk => ?_) (by omega)⟩
      · rw [hl k (by simp only [nWord]; omega), slotLiftsC,
          List.getD_append _ _ _ _ (by rw [length_slotLiftsC]; exact hk)]
      · rw [Nat.add_assoc, hl (nWord f + k) (by simp only [nWord]; omega), slotLiftsC,
          List.getD_append_right _ _ _ _ (by rw [length_slotLiftsC]; omega), length_slotLiftsC,
          Nat.add_sub_cancel_left]
  | .tensor f g, ρ, off, hl, hN => by
      have hN' : off + (nWord f + nWord g) ≤ N := hN
      refine ⟨wordNodesFit_nodeSlotLifts lifts N f _ off (fun k hk => ?_) (by omega),
        wordNodesFit_nodeSlotLifts lifts N g ρ (off + nWord f) (fun k hk => ?_) (by omega)⟩
      · rw [hl k (by simp only [nWord]; omega), slotLiftsC,
          List.getD_append _ _ _ _ (by rw [length_slotLiftsC]; exact hk)]
      · rw [Nat.add_assoc, hl (nWord f + k) (by simp only [nWord]; omega), slotLiftsC,
          List.getD_append_right _ _ _ _ (by rw [length_slotLiftsC]; omega), length_slotLiftsC,
          Nat.add_sub_cancel_left]

variable [Fintype H] (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K}
  {act : H → RT.Perms → RT.Perms} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (P : DecoProgram) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H))
  (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (κ : ℕ → H)
  (hun : ∀ x, RT.readerCount x = readers (untyped x))
  (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
  (hΓ : ∀ h, pv h ∈ Γ) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

end Cups

end SymPlGH.Record.Direct
