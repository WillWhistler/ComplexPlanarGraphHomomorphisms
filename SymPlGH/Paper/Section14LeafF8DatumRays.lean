module

public import SymPlGH.Paper.QuadraticPhaseType
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryRays
public import SymPlGH.Core.ProjectiveCoefficientExtension

/-!
# Finite rays of a bicharacter block on `ℤ/8` with quadratic fields

Let `P` be a two-sorted presentation on eight colours per shore, read in `ℂ` through a ring map
`embed`, whose block is a unit bicharacter `e` of `ℤ/8` and whose fields are quadratic marks. Then
for every ordered word of shore types the plane gadgets of `P` have finitely many rays
(`finite_rays_of_unitBichar`).

The value of a gadget at the colours of its ports, read in `ℂ`, is a sum over the colourings of the
inner vertices of products of bicharacter entries, equality indicators at the ports and quadratic
marks; so it is a quadratic mark of the port colours (`isQuadraticMark_tensorAt`), and its tensor is
the extension of that mark by zero to the colourings of the wrong shores
(`embed_tensor_eq_extendWord`). Quadratic marks on a group killed by `8` lie on finitely many lines
(Lemma 11.3, `QuadraticPhase.finite_lines_of_marks`); planarity is not used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LeafF8Datum

open SymPlGH.TwoSorted SymPlGH.Paper.QuadraticPhase
open scoped BigOperators Classical

/-! ## Pinned sums of a unit bicharacter -/

/-- The weight `m` at a vertex, cut down to the colour `b` if the vertex is pinned to `b`. -/
def pinWeight (m : ZMod 8 → ℂ) (p : Option (ZMod 8)) (x : ZMod 8) : ℂ :=
  if ∀ b ∈ p, x = b then m x else 0

theorem pinWeight_none (m : ZMod 8 → ℂ) (x : ZMod 8) : pinWeight m none x = m x := by
  unfold pinWeight
  rw [ite_eq_left (by intro b hb; cases hb)]

theorem pinWeight_some (m : ZMod 8 → ℂ) (b x : ZMod 8) :
    pinWeight m (some b) x = (if x = b then 1 else 0) * m x := by
  unfold pinWeight
  by_cases h : x = b
  · rw [ite_eq_left (fun c hc => by rw [Option.mem_def, Option.some.injEq] at hc; rw [h, hc]), ite_eq_left h,
      one_mul]
  · rw [ite_eq_right (fun hc => h (hc b rfl)), ite_eq_right h, zero_mul]

theorem isQuadraticMark_const_one {A : Type} [AddCommGroup A] :
    IsQuadraticMark (fun _ : A => (1 : ℂ)) := by
  have h := isQuadraticMark_cosetIndicator (⊤ : AddSubgroup A) 0
  simpa using h

section Pinned

variable {L R E : Type} [Fintype L] [Fintype R] [Fintype E] {k : ℕ}

/-- The sum over the colourings of the vertices of a bipartite multigraph with edge ends `row`,
`col`: one entry of `e` per edge, the weights `m`, `w`, and the vertices pinned by `lp`, `rp` to
the colours `a` of `k` ports. -/
def pinnedSum (e : ZMod 8 → ZMod 8 → ℂ) (row : E → L) (col : E → R) (m : L → ZMod 8 → ℂ)
    (w : R → ZMod 8 → ℂ) (lp : L → Option (Fin k)) (rp : R → Option (Fin k)) (a : Fin k → ZMod 8) :
    ℂ :=
  ∑ x : L → ZMod 8, ∑ y : R → ZMod 8,
    (∏ f, e (x (row f)) (y (col f))) * (∏ v, pinWeight (m v) ((lp v).map a) (x v)) *
      ∏ c, pinWeight (w c) ((rp c).map a) (y c)

/-- The weight at a vertex pinned by `p`, as a function of the port colours and its own colour, is a
quadratic mark. -/
theorem isQuadraticMark_pinWeight {V : Type} [AddCommGroup V] (m : ZMod 8 → ℂ) (hm : IsQuadraticMark m)
    (p : Option (Fin k)) (read : (Fin k → ZMod 8) × V →+ ZMod 8) :
    IsQuadraticMark fun h : (Fin k → ZMod 8) × V => pinWeight m (p.map h.1) (read h) := by
  cases p with
  | none =>
    simp only [Option.map_none, pinWeight_none]
    exact hm.comp read
  | some i =>
    simp only [Option.map_some, pinWeight_some]
    exact (isQuadraticMark_eqIndicator read
      ((Pi.evalAddMonoidHom (fun _ : Fin k => ZMod 8) i).comp
        (AddMonoidHom.fst (Fin k → ZMod 8) V))).mul (hm.comp read)

/-- **A pinned sum of a unit bicharacter with quadratic weights is a quadratic mark** of the colours
of the ports. -/
theorem isQuadraticMark_pinnedSum {e : ZMod 8 → ZMod 8 → ℂ} (he : IsUnitBichar e) (row : E → L)
    (col : E → R) {m : L → ZMod 8 → ℂ} (hm : ∀ v, IsQuadraticMark (m v)) {w : R → ZMod 8 → ℂ}
    (hw : ∀ c, IsQuadraticMark (w c)) (lp : L → Option (Fin k)) (rp : R → Option (Fin k)) :
    IsQuadraticMark (pinnedSum e row col m w lp rp) := by
  let M : (Fin k → ZMod 8) × ((L → ZMod 8) × (R → ZMod 8)) → ℂ := fun h =>
    (∏ f, e (h.2.1 (row f)) (h.2.2 (col f))) * (∏ v, pinWeight (m v) ((lp v).map h.1) (h.2.1 v)) *
      ∏ c, pinWeight (w c) ((rp c).map h.1) (h.2.2 c)
  have hM : IsQuadraticMark M := by
    refine IsQuadraticMark.mul (IsQuadraticMark.mul ?_ ?_) ?_
    · refine isQuadraticMark_prod Finset.univ _ fun f _ => ?_
      exact he.isQuadraticMark.comp (AddMonoidHom.mk'
        (fun h : (Fin k → ZMod 8) × ((L → ZMod 8) × (R → ZMod 8)) => (h.2.1 (row f), h.2.2 (col f)))
        fun _ _ => rfl)
    · refine isQuadraticMark_prod Finset.univ _ fun v _ => ?_
      exact isQuadraticMark_pinWeight (m v) (hm v) (lp v) (AddMonoidHom.mk'
        (fun h : (Fin k → ZMod 8) × ((L → ZMod 8) × (R → ZMod 8)) => h.2.1 v) fun _ _ => rfl)
    · refine isQuadraticMark_prod Finset.univ _ fun c _ => ?_
      exact isQuadraticMark_pinWeight (w c) (hw c) (rp c) (AddMonoidHom.mk'
        (fun h : (Fin k → ZMod 8) × ((L → ZMod 8) × (R → ZMod 8)) => h.2.2 c) fun _ _ => rfl)
  have hs := hM.sum_snd
  convert hs using 2 with a
  unfold pinnedSum
  rw [Fintype.sum_prod_type]

end Pinned

/-! ## The gadgets of a presentation on eight colours -/

variable {P : Presentation 8 8} (embed : P.field.K →+* ℂ)

/-- The colouring of the ports of a word of shore types by the colours `a`, each on its own shore. -/
def colourAt {n : ℕ} (word : Fin n → Bool) (a : Fin n → ZMod 8) : Fin n → Fin 8 ⊕ Fin 8 :=
  fun i => if word i then .inr (a i) else .inl (a i)

theorem shoreSide_colourAt {n : ℕ} (word : Fin n → Bool) (a : Fin n → ZMod 8) (i : Fin n) :
    shoreSide (colourAt word a i) = word i := by
  unfold colourAt
  cases word i <;> rfl

/-- The functions of the port colours, extended by zero to the colourings with a port on the wrong
shore. -/
def extendWord {n : ℕ} (word : Fin n → Bool) :
    ((Fin n → ZMod 8) → ℂ) →ₗ[ℂ] ((Fin n → Fin 8 ⊕ Fin 8) → ℂ) where
  toFun T c := if ∀ i, shoreSide (c i) = word i then T (fun i => Sum.elim id id (c i)) else 0
  map_add' T T' := by funext c; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' t T := by
    funext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem colourAt_elim {n : ℕ} {word : Fin n → Bool} (c : Fin n → Fin 8 ⊕ Fin 8)
    (hc : ∀ i, shoreSide (c i) = word i) : colourAt word (fun i => Sum.elim id id (c i)) = c := by
  funext i
  unfold colourAt
  rcases hci : c i with x | x
  · have hw : word i = false := by rw [← hc i, hci]; rfl
    simp only [hw, hci, Bool.false_eq_true, ite_false]
    rfl
  · have hw : word i = true := by rw [← hc i, hci]; rfl
    simp only [hw, hci, ite_true]
    rfl

variable {R : ResiduePalette P} {n : ℕ} {word : Fin n → Bool}

/-- **The tensor of a gadget read in `ℂ`** is the extension by zero of its values at the colours of
its ports on their shores. -/
theorem embed_tensor_eq_extendWord (G : ResidueBoundaryGadget R word) :
    embed ∘ G.tensor = extendWord word (fun a => embed (G.tensor (colourAt word a))) := by
  funext c
  simp only [Function.comp_apply, extendWord, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases ht : ∀ i, shoreSide (c i) = word i
  · rw [ite_eq_left ht, colourAt_elim c ht]
  · rw [ite_eq_right ht]
    unfold ResidueBoundaryGadget.tensor
    rw [ite_eq_right ht, map_zero]

/-- The port at a left vertex of a gadget, if it is a port. -/
def leftPort (G : ResidueBoundaryGadget R word) (v : Fin G.input.graph.val.leftVertices) :
    Option (Fin n) :=
  if h : ∃ i, G.ports i = .inl v then some (Classical.choose h) else none

/-- The port at a right vertex of a gadget, if it is a port. -/
def rightPort (G : ResidueBoundaryGadget R word) (c : Fin G.input.graph.val.rightVertices) :
    Option (Fin n) :=
  if h : ∃ i, G.ports i = .inr c then some (Classical.choose h) else none

theorem leftPin_colourAt (G : ResidueBoundaryGadget R word) (a : Fin n → ZMod 8)
    (v : Fin G.input.graph.val.leftVertices) :
    (portState G.ports (colourAt word a) (.inl v)).bind leftState = (leftPort G v).map a := by
  unfold portState leftPort
  by_cases h : ∃ i, G.ports i = .inl v
  · rw [dite_eq_left h, dite_eq_left h]
    have t := G.typed (Classical.choose h)
    rw [Classical.choose_spec h] at t
    have hw : word (Classical.choose h) = false := t.symm
    rw [show colourAt word a (Classical.choose h) = .inl (a (Classical.choose h)) by simp [colourAt, hw]]
    rfl
  · rw [dite_eq_right h, dite_eq_right h]
    rfl

theorem rightPin_colourAt (G : ResidueBoundaryGadget R word) (a : Fin n → ZMod 8)
    (c : Fin G.input.graph.val.rightVertices) :
    (portState G.ports (colourAt word a) (.inr c)).bind rightState = (rightPort G c).map a := by
  unfold portState rightPort
  by_cases h : ∃ i, G.ports i = .inr c
  · rw [dite_eq_left h, dite_eq_left h]
    have t := G.typed (Classical.choose h)
    rw [Classical.choose_spec h] at t
    have hw : word (Classical.choose h) = true := t.symm
    rw [show colourAt word a (Classical.choose h) = .inr (a (Classical.choose h)) by simp [colourAt, hw]]
    rfl
  · rw [dite_eq_right h, dite_eq_right h]
    rfl

/-- The weight of a list of fields, read in `ℂ`. -/
def markWeight {m : ℕ} (read : Fin m → Fin 8 → P.field.K) (marks : List (Fin m)) (x : ZMod 8) : ℂ :=
  embed ((marks.map fun mark => read mark x).prod)

theorem embed_pinnedMarkWeight {m : ℕ} (read : Fin m → Fin 8 → P.field.K) (marks : List (Fin m))
    (pin : Option (Fin 8)) (x : Fin 8) :
    embed (pinnedMarkWeight read marks pin x) = pinWeight (markWeight embed read marks) pin x := by
  unfold pinnedMarkWeight pinWeight markWeight
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · exact map_zero embed

theorem isQuadraticMark_markWeight {m : ℕ} (read : Fin m → Fin 8 → P.field.K)
    (hread : ∀ i, IsQuadraticMark (fun x : ZMod 8 => embed (read i x))) (marks : List (Fin m)) :
    IsQuadraticMark (markWeight embed read marks) := by
  induction marks with
  | nil =>
    have e : markWeight embed read [] = fun _ => 1 := by
      funext x; simp [markWeight]
    rw [e]; exact isQuadraticMark_const_one
  | cons a t ih =>
    have e : markWeight embed read (a :: t) = fun x => embed (read a x) * markWeight embed read t x := by
      funext x; simp [markWeight]
    rw [e]; exact (hread a).mul ih

/-- **The value of a gadget at the colours of its ports is a pinned sum.** -/
theorem embed_tensor_colourAt {e : ZMod 8 → ZMod 8 → ℂ} (hblock : ∀ x y, embed (P.block x y) = e x y)
    (G : ResidueBoundaryGadget R word) (a : Fin n → ZMod 8) :
    embed (G.tensor (colourAt word a)) =
      pinnedSum e
        (fun f => (⟨(G.input.graph.val.edges.get f).1,
          (Classical.choose G.input.graph.property f).1⟩ : Fin G.input.graph.val.leftVertices))
        (fun f => (⟨(G.input.graph.val.edges.get f).2,
          (Classical.choose G.input.graph.property f).2⟩ : Fin G.input.graph.val.rightVertices))
        (fun v => markWeight embed P.leftFields.get (G.input.leftMarks v))
        (fun c => markWeight embed P.rightFields.get (G.input.rightMarks c))
        (leftPort G) (rightPort G) a := by
  unfold ResidueBoundaryGadget.tensor
  rw [ite_eq_left (shoreSide_colourAt word a)]
  unfold FieldedInput.pinnedValue weightedEdgeTableValue pinnedSum
  simp only [map_sum, map_mul, map_prod, hblock, leftPin_colourAt, rightPin_colourAt]
  have hu : ∀ {α : Type} (s t : Fintype α), @Finset.univ α s = @Finset.univ α t :=
    fun s t => by rw [Subsingleton.elim s t]
  refine Finset.sum_congr (hu _ _) fun x _ => Finset.sum_congr (hu _ _) fun y _ => ?_
  congr 2
  all_goals first
    | (funext v; exact embed_pinnedMarkWeight embed _ _ _ _)
    | exact Finset.prod_congr (hu _ _) fun v _ => embed_pinnedMarkWeight embed _ _ _ _

/-- **The values of a gadget at the colours of its ports form a quadratic mark.** -/
theorem isQuadraticMark_tensorAt {e : ZMod 8 → ZMod 8 → ℂ} (he : IsUnitBichar e)
    (hblock : ∀ x y, embed (P.block x y) = e x y)
    (hl : ∀ i, IsQuadraticMark (fun x : ZMod 8 => embed (P.leftFields.get i x)))
    (hr : ∀ i, IsQuadraticMark (fun x : ZMod 8 => embed (P.rightFields.get i x)))
    (G : ResidueBoundaryGadget R word) :
    IsQuadraticMark (fun a => embed (G.tensor (colourAt word a))) := by
  have e : (fun a => embed (G.tensor (colourAt word a))) = pinnedSum e _ _ _ _ _ _ :=
    funext (embed_tensor_colourAt embed hblock G)
  rw [e]
  exact isQuadraticMark_pinnedSum he _ _ (fun v => isQuadraticMark_markWeight embed _ hl _)
    (fun c => isQuadraticMark_markWeight embed _ hr _) _ _

/-- **Finite rays from a unit bicharacter block on `ℤ/8` and quadratic fields** (Lemma 11.3): at
every ordered word of shore types, the gadgets have finitely many rays. -/
theorem finite_rays_of_unitBichar {e : ZMod 8 → ZMod 8 → ℂ} (he : IsUnitBichar e)
    (hblock : ∀ x y, embed (P.block x y) = e x y)
    (hl : ∀ i, IsQuadraticMark (fun x : ZMod 8 => embed (P.leftFields.get i x)))
    (hr : ∀ i, IsQuadraticMark (fun x : ZMod 8 => embed (P.rightFields.get i x)))
    (R : ResiduePalette P) {n : ℕ} (word : Fin n → Bool) :
    (ResidueBoundaryGadget.rays R word).Finite := by
  have kill : ∀ h : Fin n → ZMod 8, 8 • h = 0 := by
    intro h
    funext i
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
    rw [show ((8 : ℕ) : ZMod 8) = 0 from rfl, zero_mul]
  have lines := (finite_lines_of_marks {T : (Fin n → ZMod 8) → ℂ | IsQuadraticMark T}
    (fun _ h => h) 8 (by norm_num) kill).image (fun ray => ray.map (extendWord word))
  refine (finite_projectiveRays_of_coefficientMap embed
    {f | ∃ G : ResidueBoundaryGadget R word, f = G.tensor} (lines.subset ?_)).subset ?_
  · rintro _ ⟨_, ⟨_, ⟨G, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, isQuadraticMark_tensorAt embed he hblock hl hr G, rfl⟩, ?_⟩
    change Submodule.map _ (Submodule.span ℂ _) = Submodule.span ℂ _
    rw [Submodule.map_span, Set.image_singleton]
    exact congrArg (fun f => Submodule.span ℂ {f}) (embed_tensor_eq_extendWord embed G).symm
  · rintro _ ⟨G, -, rfl⟩
    exact ⟨G.tensor, ⟨G, rfl⟩, rfl⟩

end SymPlGH.Paper.LeafF8Datum
