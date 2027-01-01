module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.WordEmbed
public import SymPlGH.Algebra.Super.PairInduction
public import SymPlGH.Evaluation.Odd.Overlap.Labelled.Reduction

/-!
# The factorization of the operators of a block word

See Section 15.

The factors of the sites of a word `w`, carried into the operators of the spin space of `w` by the
graded embeddings (`slotSub`), form a graded factorization of `End(S_w)` (`wordFact`): each is
graded-simple, factors at one position supercommute by the site factorization and factors at
different positions by `embedAt_comm`, and the ordered products span because on `t :: w` they are
the products `(x ⊗ 1) · twist(Y)` of an ordered product `x` of the site and one `Y` of the rest
(`wordFact_span`). The factors are indexed by `Fin (slotCount F w)`, in the order of the positions
and then of the factors of a site (`slotEquiv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot)
open Structure ShiftClock
open Algebra.Super (IsHom evenPart oddPart gradingOp GradedStarSub Supercommutes)

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} (F : ∀ t, SiteFactorization C t)

/-! ### Slots -/

/-- The number of factor slots of a word. -/
def slotCount : List (Fin S.types) → ℕ
  | [] => 0
  | t :: w => (F t).m + slotCount w

/-- The slots of `t :: w`: the factors of `t`, then the slots of `w`. -/
def slotCons (t : Fin S.types) (w : List (Fin S.types)) : Fin (F t).m ⊕ Slot F w ≃ Slot F (t :: w) where
  toFun := Sum.elim (fun i => ⟨0, i⟩) (fun s => ⟨s.1.succ, s.2⟩)
  invFun s := Fin.cases (motive := fun p => Fin (F (t :: w)[p]).m → Fin (F t).m ⊕ Slot F w)
    (fun j => Sum.inl j) (fun p j => Sum.inr ⟨p, j⟩) s.1 s.2
  left_inv := by
    rintro (i | ⟨p, j⟩)
    · rfl
    · rfl
  right_inv := by
    rintro ⟨p, j⟩
    induction p using Fin.cases with
    | zero => rfl
    | succ p => rfl

/-- **The indexing of the slots of a word.** -/
def slotEquiv : (w : List (Fin S.types)) → Fin (slotCount F w) ≃ Slot F w
  | [] => @Equiv.equivOfIsEmpty _ _ (by simp [slotCount])
      (by constructor; rintro ⟨p, -⟩; exact Fin.elim0 p)
  | t :: w => finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) (slotEquiv w)).trans
      (slotCons F t w))

/-- Slots of the first letter correspond to the first block of word slots. -/
theorem slotEquiv_castAdd (t : Fin S.types) (w : List (Fin S.types)) (i : Fin (F t).m) :
    slotEquiv F (t :: w) (Fin.castAdd (slotCount F w) i) = ⟨0, i⟩ := by
  change slotCons F t w ((Equiv.sumCongr (Equiv.refl _) (slotEquiv F w))
    (finSumFinEquiv.symm (Fin.castAdd (slotCount F w) i))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- Slots of later letters correspond to the shifted word slots of the tail. -/
theorem slotEquiv_natAdd (t : Fin S.types) (w : List (Fin S.types)) (j : Fin (slotCount F w)) :
    slotEquiv F (t :: w) (Fin.natAdd (F t).m j) =
      ⟨(slotEquiv F w j).1.succ, (slotEquiv F w j).2⟩ := by
  change slotCons F t w ((Equiv.sumCongr (Equiv.refl _) (slotEquiv F w))
    (finSumFinEquiv.symm (Fin.natAdd (F t).m j))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

/-! ### The embedded factors -/

/-- The graded embedding as an algebra homomorphism. -/
def embedAlg (w : List (Fin S.types)) (p : Fin w.length) :
    SiteMat S w[p] →ₐ[ℂ] Matrix (SpinIdx S w) (SpinIdx S w) ℂ where
  toFun := embedAt w p
  map_one' := LabelledProd.embedAt_one w p
  map_mul' := embedAt_mul w p
  map_zero' := by
    have := embedAt_smul w p 0 0
    rwa [zero_smul, zero_smul] at this
  map_add' := embedAt_add w p
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, embedAt_smul,
      LabelledProd.embedAt_one]

/-- Embedding at a slot commutes with taking even and odd parts. -/
theorem embedAt_evenPart (w : List (Fin S.types)) (p : Fin w.length) (x : SiteMat S w[p]) :
    evenPart (wpar w) (embedAt w p x) = embedAt w p (evenPart (sitePar S w[p]) x) ∧
      oddPart (wpar w) (embedAt w p x) = embedAt w p (oddPart (sitePar S w[p]) x) := by
  have e : embedAt w p (evenPart (sitePar S w[p]) x) + embedAt w p (oddPart (sitePar S w[p]) x) =
      evenPart (wpar w) (embedAt w p x) + oddPart (wpar w) (embedAt w p x) := by
    rw [← embedAt_add, Algebra.Super.evenPart_add_oddPart, Algebra.Super.evenPart_add_oddPart]
  have := Algebra.Super.isHom_unique (embedAt_isHom' w p (Algebra.Super.isHom_evenPart x))
    (embedAt_isHom' w p (Algebra.Super.isHom_oddPart x)) (Algebra.Super.isHom_evenPart _)
    (Algebra.Super.isHom_oddPart _) e
  exact ⟨this.1.symm, this.2.symm⟩

/-- **The embedded factor of a slot.** -/
def slotSub (w : List (Fin S.types)) (s : Slot F w) : GradedStarSub (wpar w) where
  carrier := ((F w[s.1]).factor s.2).carrier.map (embedAlg w s.1)
  star_mem x hx := by
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
    exact Subalgebra.mem_map.2 ⟨yᴴ, ((F w[s.1]).factor s.2).star_mem y hy,
      (embedAt_conjTranspose w s.1 y).symm⟩
  graded_mem x hx := by
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
    refine Subalgebra.mem_map.2 ⟨_, ((F w[s.1]).factor s.2).graded_mem y hy, ?_⟩
    exact (embedAt_grading w s.1 y).symm

/-- The carrier of the slot subalgebra is the slot factor. -/
theorem coe_slotSub (w : List (Fin S.types)) (s : Slot F w) :
    ((slotSub F w s).carrier : Set (Matrix (SpinIdx S w) (SpinIdx S w) ℂ)) = slotFactor F w s := by
  simp [slotSub, slotFactor, embedAlg]

/-- Supercommutation is reflected by the embedding at one position. -/
theorem embedAt_supercommutes_iff (w : List (Fin S.types)) [Nonempty (SpinIdx S w)]
    (p : Fin w.length) (x y : SiteMat S w[p]) :
    Supercommutes (wpar w) (embedAt w p x) (embedAt w p y) ↔
      Supercommutes (sitePar S w[p]) x y := by
  rw [Algebra.Super.supercommutes_iff_parts, Algebra.Super.supercommutes_iff_parts]
  obtain ⟨hx0, hx1⟩ := embedAt_evenPart w p x
  obtain ⟨hy0, hy1⟩ := embedAt_evenPart w p y
  rw [hx0, hx1, hy0, hy1]
  simp only [← embedAt_mul]
  have inj : ∀ a b : SiteMat S w[p], embedAt w p a = embedAt w p b ↔ a = b := by
    intro a b
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have := embedAt_injective w p (a - b) (by
      rw [sub_eq_add_neg, embedAt_add, ← neg_one_smul ℂ b, embedAt_smul, h]; simp)
    exact sub_eq_zero.1 this
  have neg : ∀ a : SiteMat S w[p], -embedAt w p a = embedAt w p (-a) := by
    intro a; rw [← neg_one_smul ℂ a, embedAt_smul, neg_one_smul]
  simp only [neg, inj]

/-- Embeddings at different positions supercommute. -/
theorem embedAt_supercommutes_ne (w : List (Fin S.types)) {p q : Fin w.length} (hpq : p ≠ q)
    (x : SiteMat S w[p]) (y : SiteMat S w[q]) :
    Supercommutes (wpar w) (embedAt w p x) (embedAt w q y) := by
  rw [Algebra.Super.supercommutes_iff_parts]
  obtain ⟨hx0, hx1⟩ := embedAt_evenPart w p x
  obtain ⟨hy0, hy1⟩ := embedAt_evenPart w q y
  rw [hx0, hx1, hy0, hy1]
  have c := fun d e (a : SiteMat S w[p]) (b : SiteMat S w[q]) ha hb =>
    embedAt_comm w p q hpq d e a b ha hb
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [c 0 0 _ _ (Algebra.Super.isHom_evenPart x) (Algebra.Super.isHom_evenPart y)]
    simp [Algebra.Super.sgn_zero]
  · rw [c 0 1 _ _ (Algebra.Super.isHom_evenPart x) (Algebra.Super.isHom_oddPart y)]
    simp [Algebra.Super.sgn_zero]
  · rw [c 1 0 _ _ (Algebra.Super.isHom_oddPart x) (Algebra.Super.isHom_evenPart y)]
    simp [Algebra.Super.sgn_zero]
  · rw [c 1 1 _ _ (Algebra.Super.isHom_oddPart x) (Algebra.Super.isHom_oddPart y)]
    simp [Algebra.Super.sgn_one]

/-- Each slot subalgebra is graded simple. -/
theorem slotSub_simple (w : List (Fin S.types)) (s : Slot F w) :
    Algebra.Super.GradedSimple (slotSub F w s) := by
  by_cases hne : Nonempty (SpinIdx S w)
  · intro z hz hzc
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hz
    have hxc : x ∈ Algebra.Super.gradedCommutant (sitePar S w[s.1])
        ((F w[s.1]).factor s.2).carrier := by
      intro y hy
      have := hzc _ (Subalgebra.mem_map.2 ⟨y, hy, rfl⟩)
      exact (embedAt_supercommutes_iff w s.1 x y).1 this
    obtain ⟨c, hc⟩ := (F w[s.1]).simple s.2 x hx hxc
    refine ⟨c, ?_⟩
    change embedAt w s.1 x = _
    rw [hc, embedAt_smul, LabelledProd.embedAt_one]
  · intro z _ _
    refine ⟨0, ?_⟩
    ext a; exact absurd ⟨a⟩ hne

/-! ### The factorization -/

/-- Ordered products over a list of families. -/
theorem list_prod_twistUp (t : Fin S.types) {w : List (Fin S.types)} :
    ∀ l : List (Matrix (SpinIdx S w) (SpinIdx S w) ℂ),
      (l.map (twistUp t)).prod = twistUp t l.prod
  | [] => by simp [twistUp_one]
  | Y :: l => by rw [List.map_cons, List.prod_cons, List.prod_cons, list_prod_twistUp t l, twistUp_mul]

/-- A product of matrices tensored with the identity is the product tensored with the identity. -/
theorem list_prod_kron_one (t : Fin S.types) (w : List (Fin S.types)) :
    ∀ l : List (SiteMat S t),
      (l.map fun x => x ⊗ₖ (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ)).prod = l.prod ⊗ₖ 1
  | [] => by simp
  | x :: l => by
    rw [List.map_cons, List.prod_cons, List.prod_cons, list_prod_kron_one t w l, ← mul_kronecker_mul,
      Matrix.one_mul]

/-- The set of ordered products of a word. -/
def prodSet (w : List (Fin S.types)) : Set (Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :=
  {x | ∃ f : Fin (slotCount F w) → Matrix (SpinIdx S w) (SpinIdx S w) ℂ,
    (∀ i, f i ∈ (slotSub F w (slotEquiv F w i)).carrier) ∧ x = (List.ofFn f).prod}

/-- The set of ordered products of the factors of a site. -/
def siteProdSet (t : Fin S.types) : Set (SiteMat S t) :=
  {x | ∃ f : Fin (F t).m → SiteMat S t, (∀ i, f i ∈ ((F t).factor i).carrier) ∧
    x = (List.ofFn f).prod}

/-- A site product tensored with the identity, times a twisted lift of a word product, is a word
    product of `t :: w`. -/
theorem mem_prodSet_cons (t : Fin S.types) (w : List (Fin S.types)) {x : SiteMat S t}
    (hx : x ∈ siteProdSet F t) {Y : Matrix (SpinIdx S w) (SpinIdx S w) ℂ} (hY : Y ∈ prodSet F w) :
    (x ⊗ₖ (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ)) * twistUp t Y ∈ prodSet F (t :: w) := by
  obtain ⟨g, hg, rfl⟩ := hx
  obtain ⟨h, hh, rfl⟩ := hY
  choose y hy hyh using fun j => Subalgebra.mem_map.1 (hh j)
  set f : Fin (slotCount F (t :: w)) → Matrix (SpinIdx S (t :: w)) (SpinIdx S (t :: w)) ℂ :=
    Fin.addCases (fun i => g i ⊗ₖ (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ))
      (fun j => twistUp t (h j))
  refine ⟨f, fun k => ?_, ?_⟩
  · induction k using Fin.addCases with
    | left i =>
      simp only [f, Fin.addCases_left]
      rw [slotEquiv_castAdd]
      refine Subalgebra.mem_map.2 ⟨g i, hg i, ?_⟩
      exact embedAt_cons_zero t (g i)
    | right j =>
      simp only [f, Fin.addCases_right]
      rw [slotEquiv_natAdd]
      refine Subalgebra.mem_map.2 ⟨y j, hy j, ?_⟩
      change embedAt (t :: w) (slotEquiv F w j).1.succ (y j) = _
      rw [embedAt_cons_succ]
      congr 1
      exact hyh j
  · change _ = (List.ofFn (n := (F t).m + slotCount F w) f).prod
    rw [List.ofFn_add, List.prod_append]
    have e1 : (List.ofFn fun i : Fin (F t).m =>
        f (i.castLE (Nat.le_add_right (F t).m (slotCount F w)))).prod =
        (List.ofFn g).prod ⊗ₖ (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) := by
      rw [← list_prod_kron_one, List.map_ofFn]
      congr 2
      funext i
      change f (Fin.castAdd _ i) = _
      simp only [f, Fin.addCases_left, Function.comp]
    have e2 : (List.ofFn fun j : Fin (slotCount F w) => f (j.natAdd (F t).m)).prod =
        twistUp t (List.ofFn h).prod := by
      rw [← list_prod_twistUp, List.map_ofFn]
      congr 2
      funext j
      simp only [f, Fin.addCases_right, Function.comp]
    exact (congrArg₂ (· * ·) e1 e2).symm

/-- A subspace containing every matrix unit is everything. -/
theorem span_single_le {m : Type} [Fintype m] [DecidableEq m] (V : Submodule ℂ (Matrix m m ℂ))
    (h : ∀ a b, Matrix.single a b (1 : ℂ) ∈ V) : V = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [matrix_eq_sum_single x]
  refine V.sum_mem fun a _ => V.sum_mem fun b _ => ?_
  have : Matrix.single a b (x a b) = x a b • Matrix.single a b (1 : ℂ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [this]
  exact V.smul_mem _ (h a b)

/-- **The ordered products of a word span.** -/
theorem span_prodSet : ∀ w : List (Fin S.types), Submodule.span ℂ (prodSet F w) = ⊤
  | [] => by
    apply span_single_le
    intro a b
    have h1 : (1 : Matrix (SpinIdx S []) (SpinIdx S []) ℂ) ∈ prodSet F [] :=
      ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [slotCount]⟩
    have : Matrix.single a b (1 : ℂ) = 1 := by
      ext i j; cases a; cases b; cases i; cases j; simp
    rw [this]
    exact Submodule.subset_span h1
  | t :: w => by
    set V := Submodule.span ℂ (prodSet F (t :: w))
    have ih := span_prodSet w
    have hsite : Submodule.span ℂ (siteProdSet F t) = ⊤ := (F t).span
    -- bilinear extension
    have bil : ∀ (x : SiteMat S t) (Y : Matrix (SpinIdx S w) (SpinIdx S w) ℂ),
        (x ⊗ₖ (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ)) * twistUp t Y ∈ V := by
      intro x Y
      have hx : x ∈ Submodule.span ℂ (siteProdSet F t) := by rw [hsite]; trivial
      have hY : Y ∈ Submodule.span ℂ (prodSet F w) := by rw [ih]; trivial
      induction hx using Submodule.span_induction with
      | mem x hx =>
        induction hY using Submodule.span_induction with
        | mem Y hY => exact Submodule.subset_span (mem_prodSet_cons F t w hx hY)
        | zero =>
          have : twistUp t (0 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) = 0 := by
            have := twistUp_smul t (0 : ℂ) (0 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ)
            simpa using this
          rw [this, Matrix.mul_zero]; exact V.zero_mem
        | add Y Z _ _ hY hZ => rw [twistUp_add, Matrix.mul_add]; exact V.add_mem hY hZ
        | smul c Y _ hY => rw [twistUp_smul, Matrix.mul_smul]; exact V.smul_mem c hY
      | zero => rw [zero_kronecker, Matrix.zero_mul]; exact V.zero_mem
      | add x z _ _ hx hz => rw [add_kronecker, Matrix.add_mul]; exact V.add_mem hx hz
      | smul c x _ hx => rw [smul_kronecker, Matrix.smul_mul]; exact V.smul_mem c hx
    apply span_single_le
    rintro ⟨a, a'⟩ ⟨b, b'⟩
    set e := wpar w a' + wpar w b'
    have hE : IsHom (wpar w) e (Matrix.single a' b' (1 : ℂ)) := by
      intro i j h
      rw [Matrix.single_apply] at h
      split_ifs at h with hij
      · obtain ⟨rfl, rfl⟩ := hij; rfl
      · exact absurd rfl h
    have := bil (Matrix.single a b (1 : ℂ) * gradPow t e) (Matrix.single a' b' 1)
    rw [twistUp_hom t hE, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, gradPow_mul,
      show e + e = 0 by rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul], gradPow_zero,
      Matrix.mul_one, single_kronecker_single, mul_one] at this
    exact this

/-- **The factorization of the operators of a word.** -/
def wordFact (w : List (Fin S.types)) : Algebra.Super.Factorization (wpar w) where
  m := slotCount F w
  factor k := slotSub F w (slotEquiv F w k)
  simple k := slotSub_simple F w _
  supercommute k k' hkk' := by
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := Subalgebra.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := Subalgebra.mem_map.1 hy
    have hne : slotEquiv F w k ≠ slotEquiv F w k' := fun h => hkk' ((slotEquiv F w).injective h)
    generalize slotEquiv F w k = s at hne x' hx'
    generalize slotEquiv F w k' = s' at hne y' hy'
    obtain ⟨p, i⟩ := s
    obtain ⟨p', i'⟩ := s'
    change Supercommutes (wpar w) (embedAt w p x') (embedAt w p' y')
    by_cases hp : p = p'
    · subst hp
      have hi : i ≠ i' := fun h => hne (by rw [h])
      by_cases hne' : Nonempty (SpinIdx S w)
      · exact (embedAt_supercommutes_iff w p x' y').2 ((F w[p]).supercommute i i' hi x' hx' y' hy')
      · have : Subsingleton (Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :=
          ⟨fun a b => by ext u; exact absurd ⟨u⟩ hne'⟩
        rw [Subsingleton.elim (embedAt w p x') 0]
        exact ⟨by simp [Algebra.Super.evenPart], by simp [Algebra.Super.oddPart],
          by simp [Algebra.Super.oddPart]⟩
    · exact embedAt_supercommutes_ne w hp x' y'
  span := span_prodSet F w

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
