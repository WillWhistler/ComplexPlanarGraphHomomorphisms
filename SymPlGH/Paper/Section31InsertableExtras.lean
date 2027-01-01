module

public import SymPlGH.Paper.InsertableTogether
public import SymPlGH.Hardness.Ordinary.ClassAdjoinableReal
public import SymPlGH.Hardness.Ordinary.ClassUnaryTest

/-!
# Matrices insertable together: lists, the unary test and indicators (Section 31)

* `indexListInsertable_of_carries`: the readings of class matrices carried by a palette that
  carries the edge form an insertable list on indices.
* `indexListInsertable_append`: an insertable list stays insertable when matrices insertable
  together with it are added.
* `InsertableTogether.diag_eq`: the unary test on the diagonal (the nonzero diagonal entries of a
  matrix insertable together with a palette, with nonnegative diagonal, are one number).
* `InsertableTogether.supp`, `InsertableTogether.twin`: the indicator of the support, and the
  indicator of the entries equal to one of a matrix with entries in `[0, 1]` (thickening,
  Section 31), are insertable together with the matrix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Together

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Paper.IndexInsertable SymPlGH.Hardness.Ordinary.ProductPullback
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open SymPlGH.Paper.SeveralArguments
open scoped BigOperators Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {Pal₀ : ClassPalette P}

/-- **The way back to a list**: the readings of class matrices carried by one palette that carries
the edge form an insertable list on indices. -/
theorem indexListInsertable_of_carries (Pal : ClassPalette P) (hedge : Pal.Carries (edgeQbar P))
    {k : ℕ} (Rs : Fin k → Matrix (Fin L.order) (Fin L.order) Qbar)
    (hRs : ∀ i, Pal.Carries (classPullback L (Rs i)))
    (Ys : Fin k → Matrix (Fin L.order) (Fin L.order) ℂ)
    (read : ∀ i a b, SymPlGH.Bridge.qbarComplexEmbedding (Rs i a b) = Ys i a b) :
    IndexListInsertable L Ys := by
  obtain ⟨l₀, hl₀, read₀⟩ := hedge
  choose lc hlc readc using hRs
  let labels : Fin (k + 1) → Fin Pal.b := Fin.cons l₀ lc
  have placed : ∀ l, Pal.B (labels l) Pal.tag Pal.tag := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · exact hl₀
    · simpa only [labels, Fin.cons_succ] using hlc j
  have hlift (z : P.field.K) : Pal.F.complexEmbedding (Pal.lift z) = P.field.complexEmbedding z := by
    show SymPlGH.Bridge.qbarComplexEmbedding (Pal.F.intoQbar (Pal.lift z)) =
      SymPlGH.Bridge.qbarComplexEmbedding (P.field.intoQbar z)
    rw [Pal.lift_qbar]
  refine ⟨Pal.F, Pal.lift, fun i => Pal.M (lc i), hlift, fun i x y => ?_, ?_⟩
  · show SymPlGH.Bridge.qbarComplexEmbedding (Pal.F.intoQbar (Pal.M (lc i) x y)) = _
    rw [readc i x y]
    exact read i _ _
  · have eqM : (Fin.cons (fun x y => Pal.lift (P.interaction.table x y)) (fun i => Pal.M (lc i)) :
        Fin (k + 1) → Matrix (Fin q) (Fin q) Pal.F.K) = fun l => Pal.M (labels l) := by
      funext l
      refine Fin.cases ?_ (fun j => ?_) l
      · funext x y
        apply Pal.F.intoQbar.injective
        show Pal.F.intoQbar (Pal.lift (P.interaction.table x y)) = Pal.F.intoQbar (Pal.M l₀ x y)
        rw [read₀ x y, Pal.lift_qbar]
        rfl
      · rfl
    unfold ColourListInsertable
    rw [eqM]
    obtain ⟨access⟩ := Pal.access
    have domain := constantDomainStructuredFiniteQuery Pal.F.planarHomBasis Pal.M Pal.U Pal.dom
      Pal.B Pal.T labels Pal.tag placed
    have values : (fun l (i j : Pal.dom Pal.tag) => Pal.M (labels l) i.val j.val :
        Fin (k + 1) → Matrix (Pal.dom Pal.tag) (Pal.dom Pal.tag) Pal.F.K) =
        binaryProductColourPullback (fun x : Pal.dom Pal.tag => x.val) (fun _ => 1) (fun _ => 0)
          (fun l => Pal.M (labels l)) := by
      funext l i j
      simp [binaryProductColourPullback]
    rw [values] at domain
    have fibres : ∀ i : Fin q, Nat.card {x : Pal.dom Pal.tag // x.val = i} = 1 := by
      intro i
      have hi : i ∈ Pal.dom Pal.tag := by rw [Pal.full]; trivial
      refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => ?_⟩, ⟨⟨⟨i, hi⟩, rfl⟩⟩⟩
      exact Subtype.ext (Subtype.ext (a.2.trans b.2.symm))
    exact ⟨access.comp (domain.comp
      (uniformProductColourPullbackStructuredFiniteQuery Pal.F.planarHomBasis
        (fun x : Pal.dom Pal.tag => x.val) (fun _ => 1) (fun _ => 0) 1 one_pos fibres
        (fun l => Pal.M (labels l)) (AllPlane (k + 1))
        (fun g h => ⟨h, fun v => by simp⟩)))⟩

/-- **An insertable list stays insertable when matrices insertable together with it are added**:
the members of an insertable list on indices are insertable together with one palette `Pal₀`
carrying the edge, and for every finite family of class matrices insertable together with
`Pal₀`, the list with their readings appended is insertable. -/
theorem indexListInsertable_append {k : ℕ} {Xs : Fin k → Matrix (Fin L.order) (Fin L.order) ℂ}
    (h : IndexListInsertable L Xs) :
    ∃ Pal₀ : ClassPalette P, Pal₀.Carries (edgeQbar P) ∧
      (∀ (i : Fin k) (M : Matrix (Fin L.order) (Fin L.order) ℝ),
        (∀ a b, Xs i a b = (M a b : ℂ)) → InsertableTogether L Pal₀ M) ∧
      ∀ {m : ℕ} (Ys : Fin m → Matrix (Fin L.order) (Fin L.order) ℂ),
        (∀ j, ∃ R : Matrix (Fin L.order) (Fin L.order) Qbar, ClassTogether L Pal₀ R ∧
          ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = Ys j a b) →
        IndexListInsertable L (Fin.append Xs Ys) := by
  obtain ⟨Pal, hedge, carried⟩ := exists_carried_of_indexListInsertable L h
  refine ⟨Pal, hedge, fun i M hM => ?_, fun {m} Ys hYs => ?_⟩
  · obtain ⟨R, hR, read⟩ := carried i
    exact ⟨R, ClassTogether.of_carries hR, fun a b => by rw [read, hM]⟩
  · choose Rx hRx readx using carried
    choose Ry hRy ready using hYs
    let Rs : Fin (k + m) → Matrix (Fin L.order) (Fin L.order) Qbar := Fin.append Rx Ry
    have hRs : ∀ i, ClassTogether L Pal (Rs i) := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Rs, Fin.append_left] using ClassTogether.of_carries (hRx j)
      · simpa only [Rs, Fin.append_right] using hRy j
    obtain ⟨Pal', ext, carries⟩ :=
      ClassTogether.exists_family hRs Pal (ClassPalette.Extends.refl Pal)
    refine indexListInsertable_of_carries Pal' (ext _ hedge) Rs carries _ fun i a b => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Rs, Fin.append_left]
      exact readx j a b
    · simp only [Rs, Fin.append_right]
      exact ready j a b

namespace InsertableTogether

/-- **The unary test on the diagonal**: at a problem that is not `#P`-hard, the nonzero diagonal
entries of a matrix insertable together with a palette carrying the edge, with nonnegative
diagonal, are one number. -/
theorem diag_eq (hedge : Pal₀.Carries (edgeQbar P)) (nh : ¬ IsTuringHard P)
    {M : Matrix (Fin L.order) (Fin L.order) ℝ} (h : InsertableTogether L Pal₀ M)
    (nn : ∀ a, 0 ≤ M a a) {a b : Fin L.order} (ha : M a a ≠ 0) (hb : M b b ≠ 0) :
    M a a = M b b := by
  obtain ⟨R, hR, read⟩ := h
  obtain ⟨Pal, ext, carries⟩ := hR Pal₀ (ClassPalette.Extends.refl Pal₀)
  exact Pal.diag_eq (ext _ hedge) carries (fun e => M e e) (fun e => read e e) nn nh ha hb

/-- Products of the reading along a word. -/
theorem word_read {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    {R : Matrix (Fin L.order) (Fin L.order) Qbar}
    (read : ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = M a b)
    (zs : List (Fin L.order × Fin L.order)) :
    SymPlGH.Bridge.qbarComplexEmbedding ((zs.map fun p => R p.1 p.2).prod) =
      (((zs.map fun p => M p.1 p.2).prod : ℝ) : ℂ) := by
  induction zs with
  | nil => simp
  | cons p zs ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih, read]
    push_cast
    ring

theorem zero_iff {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    {R : Matrix (Fin L.order) (Fin L.order) Qbar}
    (read : ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = M a b) (a b : Fin L.order) :
    R a b = 0 ↔ M a b = 0 := by
  constructor
  · intro h
    have := read a b
    rw [h, map_zero] at this
    exact_mod_cast this.symm
  · intro h
    apply SymPlGH.Bridge.qbarComplexEmbedding.injective
    rw [read, h, map_zero]
    simp

/-- **The support indicator** of a matrix insertable together with a palette is insertable
together with it. -/
theorem supp {M : Matrix (Fin L.order) (Fin L.order) ℝ} (h : InsertableTogether L Pal₀ M) :
    InsertableTogether L Pal₀ (fun a b => if M a b ≠ 0 then 1 else 0) := by
  obtain ⟨R, hR, read⟩ := h
  refine ⟨RealAdjoinable.indicatorQbar (L := L) fun a b => M a b ≠ 0,
    hR.compatible ?_ ?_, fun a b => ?_⟩
  · intro a b h
    simp only [RealAdjoinable.indicatorQbar, (zero_iff read a b).mp h, ne_eq, not_true_eq_false,
      ite_false]
  · intro xs ys _ hxs hys _
    simp only [RealAdjoinable.prod_indicator]
    have hx : ∀ p ∈ xs, M p.1 p.2 ≠ 0 := fun p hp e => hxs p hp ((zero_iff read _ _).mpr e)
    have hy : ∀ p ∈ ys, M p.1 p.2 ≠ 0 := fun p hp e => hys p hp ((zero_iff read _ _).mpr e)
    split_ifs
    rfl
  · simp only [RealAdjoinable.indicatorQbar]
    split_ifs <;> simp

/-- **The twin indicator** (thickening): for a matrix insertable together with a palette, with
entries in `[0, 1]`, the indicator of its entries equal to one is insertable together with it. -/
theorem twin {M : Matrix (Fin L.order) (Fin L.order) ℝ} (h : InsertableTogether L Pal₀ M)
    (h0 : ∀ a b, 0 ≤ M a b) (h1 : ∀ a b, M a b ≤ 1) :
    InsertableTogether L Pal₀ (fun a b => if M a b = 1 then 1 else 0) := by
  obtain ⟨R, hR, read⟩ := h
  refine ⟨RealAdjoinable.indicatorQbar (L := L) fun a b => M a b = 1,
    hR.compatible ?_ ?_, fun a b => ?_⟩
  · intro a b h
    simp only [RealAdjoinable.indicatorQbar, (zero_iff read a b).mp h, zero_ne_one, ite_false]
  · intro xs ys hlen hxs hys heq
    have hM : (xs.map fun p => M p.1 p.2).prod = (ys.map fun p => M p.1 p.2).prod := by
      have := congrArg SymPlGH.Bridge.qbarComplexEmbedding heq
      rw [word_read read, word_read read] at this
      exact_mod_cast this
    simp only [RealAdjoinable.prod_indicator]
    have pos (zs : List (Fin L.order × Fin L.order)) (hz : ∀ i ∈ zs, R i.1 i.2 ≠ 0) :
        ∀ x ∈ zs.map (fun p => M p.1 p.2), 0 < x ∧ x ≤ 1 := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact ⟨(h0 _ _).lt_of_ne (fun e => hz p hp ((zero_iff read _ _).mpr e.symm)), h1 _ _⟩
    have ix := RealAdjoinable.list_prod_eq_one_iff (pos xs hxs)
    have iy := RealAdjoinable.list_prod_eq_one_iff (pos ys hys)
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at ix iy
    rw [hM] at ix
    split_ifs with hxx hyy hyy
    · rfl
    · exact absurd (iy.mp (ix.mpr hxx)) hyy
    · exact absurd (ix.mp (iy.mpr hyy)) hxx
    · rfl
  · simp only [RealAdjoinable.indicatorQbar]
    split_ifs <;> simp

end InsertableTogether

end SymPlGH.Paper.Together
