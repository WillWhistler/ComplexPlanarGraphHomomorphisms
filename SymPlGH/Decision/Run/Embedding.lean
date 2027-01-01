module

public import SymPlGH.Decision.Run.Formulas
public import SymPlGH.Decision.MatrixCode
public import SymPlGH.Statement.GHDecision
public import SymPlGH.Statement.QbarComplexEmbedding
public import SymPlGH.Bridge.PresentationComplexEmbedding
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate

/-!
# Choosing a complex embedding of the input field

Lemmas 45.3 and 17.29; the input carries no
embedding.

The input `matrixCode P` gives the multiplication table of the coordinate
basis `b₀, …, b_{d-1}` and the coordinates of the unit. A complex embedding is
a tuple `e₀, …, e_{d-1}` with `eᵢ eⱼ = ∑ₖ cᵢⱼᵏ eₖ` and `∑ₖ uₖ eₖ = 1`.
`embedAtoms c` writes these equations, with denominators cleared
(`clearDen`), as atoms in the `2d` real unknowns (real and imaginary parts).

* `embedAtoms_iff`: at the code of a presentation the atoms hold exactly at
  the images of the basis under ring homomorphisms `K →+* ℂ`.
* `selectEmbedding c`: isolating descriptions of one solution, chosen by the
  total witness search; computable (`selectEmbedding_computable`) and correct
  (`selectEmbedding_spec`).
* `ExactFieldPresentation.reembed F σ`: the same field and coordinates with
  the embedding into `Qbar` changed so that the fixed complex embedding is
  `σ` (`complexEmbedding_reembed`). A presentation re-embedded this way has
  the same matrix code and literally the same counting problem, so the same
  complexity (`isTuringHard_reembed`, `hasPolynomialTimeAlgorithm_reembed`).
  **Consequently no structural predicate needs any invariance under a change
  of embedding**: the computed run on `matrixCode P` is the run on the
  presentation `P.reembed σ` whose fixed embedding is the selected one, and
  every structural theorem of `Structure/` applies to that presentation as
  it stands.
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language Expr
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision

/-- The matrix code type. -/
abbrev Code := SymPlGH.Decision.MatrixCode.Code

/-! ### Clearing denominators -/

/-- A list of rational codes as a common positive denominator `L` and the
integers `nₖ · (L / dₖ)`. -/
def clearDen (v : List (ℤ × ℕ)) : ℕ × List ℤ :=
  ((v.map Prod.snd).prod, v.map fun c => c.1 * (((v.map Prod.snd).prod / c.2 : ℕ) : ℤ))

/-- Clearing positive denominators gives a positive common denominator. -/
theorem clearDen_pos {v : List (ℤ × ℕ)} (h : ∀ c ∈ v, 0 < c.2) : 0 < (clearDen v).1 :=
  List.prod_pos fun n hn => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hn
    exact h c hc

/-- The cleared numerators are the common denominator times the rationals. -/
theorem clearDen_getD {v : List (ℤ × ℕ)} (h : ∀ c ∈ v, 0 < c.2) {k : ℕ} (hk : k < v.length) :
    (((clearDen v).2.getD k 0 : ℤ) : ℚ) =
      ((clearDen v).1 : ℚ) * SymPlGH.Decision.MatrixCode.toRat (v[k]'hk) := by
  have hc : v[k] ∈ v := List.getElem_mem hk
  have hdvd : v[k].2 ∣ (v.map Prod.snd).prod := List.dvd_prod (List.mem_map.2 ⟨_, hc, rfl⟩)
  have hpos : (0 : ℚ) < v[k].2 := by exact_mod_cast h _ hc
  have hd : (((v.map Prod.snd).prod / v[k].2 : ℕ) : ℚ) = ((v.map Prod.snd).prod : ℚ) / v[k].2 :=
    Nat.cast_div hdvd hpos.ne'
  simp only [clearDen, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
    Option.map_some, Option.getD_some]
  rw [SymPlGH.Decision.MatrixCode.toRat_eq_div _ (h _ hc).ne']
  simp only [Int.cast_mul, Int.cast_natCast, hd]
  field_simp

/-! ### The equations of an embedding -/

/-- `p = 0` for the complex polynomial of the unknowns. -/
def CP.lc (v : List (ℤ × ℕ)) : CP := CP.lin (clearDen v).2

/-- The atoms: the unit equation and the products of basis vectors. -/
def embedAtoms (c : Code) : List Atom :=
  zeroAtoms (CP.sub (CP.lin (clearDen c.1).2) (CP.int (clearDen c.1).1)) ++
    (List.range c.1.length).flatMap fun i => (List.range c.1.length).flatMap fun j =>
      zeroAtoms (CP.sub
        (CP.mul (CP.int (clearDen ((c.2.1.getD i []).getD j [])).1) (CP.mul (CP.var i) (CP.var j)))
        (CP.lin (clearDen ((c.2.1.getD i []).getD j [])).2))

/-- The atoms hold iff the cleared equations hold. -/
theorem embedAtoms_holds_iff (c : Code) (y : ℕ → ℝ) :
    (∀ a ∈ embedAtoms c, Atom.Holds y a) ↔
      (CP.sub (CP.lin (clearDen c.1).2) (CP.int (clearDen c.1).1)).eval y = 0 ∧
      ∀ i < c.1.length, ∀ j < c.1.length,
        (CP.sub (CP.mul (CP.int (clearDen ((c.2.1.getD i []).getD j [])).1)
          (CP.mul (CP.var i) (CP.var j)))
          (CP.lin (clearDen ((c.2.1.getD i []).getD j [])).2)).eval y = 0 := by
  simp only [embedAtoms, List.mem_append, List.mem_flatMap, List.mem_range]
  constructor
  · intro h
    refine ⟨(holds_zeroAtoms y _).1 fun a ha => h a (Or.inl ha), fun i hi j hj => ?_⟩
    exact (holds_zeroAtoms y _).1 fun a ha => h a (Or.inr ⟨i, hi, j, hj, ha⟩)
  · rintro ⟨h1, h2⟩ a (ha | ⟨i, hi, j, hj, ha⟩)
    · exact (holds_zeroAtoms y _).2 h1 a ha
    · exact (holds_zeroAtoms y _).2 (h2 i hi j hj) a ha

/-! ### Linear combinations of the basis at a presentation -/

section Presentation

variable (F : ExactFieldPresentation)

/-- The value code of an element has one entry per basis element. -/
theorem valueCode_length (x : F.K) : (valueCode F x).length = F.dimension := by
  simp [valueCode]

/-- The value code of every field element has positive denominators. -/
theorem valueCode_den_pos (x : F.K) : ∀ c ∈ valueCode F x, 0 < c.2 := by
  intro c hc
  simp only [valueCode, List.mem_ofFn] at hc
  obtain ⟨k, rfl⟩ := hc
  exact Rat.den_pos _

/-- The value of the cleared linear combination of a coordinate code. -/
theorem eval_lin_valueCode (y : ℕ → ℝ) (x : F.K) :
    (CP.lin (clearDen (valueCode F x)).2).eval y =
      ((clearDen (valueCode F x)).1 : ℂ) *
        ∑ k : Fin F.dimension, (F.coordinates x k : ℂ) * CP.unknown y k := by
  rw [CP.eval_lin, Finset.mul_sum]
  have hlen : (clearDen (valueCode F x)).2.length = F.dimension := by
    simp [clearDen, valueCode]
  rw [hlen, Finset.sum_range (fun k => (((clearDen (valueCode F x)).2.getD k 0 : ℤ) : ℂ) *
    CP.unknown y k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) < (valueCode F x).length := by rw [valueCode_length]; exact k.isLt
  have key := clearDen_getD (valueCode_den_pos F x) hk
  have hv : (valueCode F x)[(k : ℕ)]'hk = ratCode (F.coordinates x k) := by
    simp [valueCode, ratCode]
  rw [hv, ratCode, SymPlGH.Decision.MatrixCode.toRat_num_den] at key
  have key' : ((((clearDen (valueCode F x)).2.getD k 0 : ℤ) : ℚ) : ℂ) =
      ((((clearDen (valueCode F x)).1 : ℚ) * F.coordinates x k : ℚ) : ℂ) := by rw [key]
  push_cast at key'
  rw [key', mul_assoc]

/-- The coordinate basis. -/
noncomputable def coordBasis : Module.Basis (Fin F.dimension) ℚ F.K :=
  Module.Basis.ofEquivFun F.coordinates
/-- The coordinate basis is the basis of the field. -/
theorem coordBasis_apply (k : Fin F.dimension) : coordBasis F k = basis F k := by
  simp [coordBasis, basis, Pi.single]


/-- The coordinates of a basis element are the indicator of its index. -/
theorem coordinates_basis (k j : Fin F.dimension) :
    F.coordinates (basis F k) j = if k = j then 1 else 0 := by
  simp [basis, Pi.single_apply, eq_comm]

/-- The candidate map `x ↦ ∑ₖ xₖ eₖ`. -/
noncomputable def sigmaLin (e : Fin F.dimension → ℂ) : F.K →ₗ[ℚ] ℂ where
  toFun x := ∑ k, (F.coordinates x k : ℂ) * e k
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, RingHom.id_apply,
      Finset.smul_sum, Rat.smul_def, mul_assoc]

/-- The linear map defined by images of the basis sends each basis element to its image. -/
theorem sigmaLin_basis (e : Fin F.dimension → ℂ) (k : Fin F.dimension) :
    sigmaLin F e (basis F k) = e k := by
  simp [sigmaLin, coordinates_basis, apply_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- Every element is the combination of the basis by its coordinates. -/
theorem sum_coordinates (x : F.K) : ∑ k, F.coordinates x k • basis F k = x := by
  have := (coordBasis F).sum_repr x
  simp only [basis]
  simpa [coordBasis] using this

/-- From the two equations, the candidate map is a ring homomorphism. -/
noncomputable def sigmaHom (e : Fin F.dimension → ℂ)
    (unit : ∑ k, (F.coordinates 1 k : ℂ) * e k = 1)
    (prod : ∀ i j, ∑ k, (F.coordinates (basis F i * basis F j) k : ℂ) * e k = e i * e j) :
    F.K →+* ℂ where
  toFun := sigmaLin F e
  map_one' := unit
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' x y := by
    have hb : ∀ i j, sigmaLin F e (basis F i * basis F j) = e i * e j := prod
    conv_lhs => rw [← sum_coordinates F x, ← sum_coordinates F y]
    rw [Finset.sum_mul_sum, map_sum]
    simp_rw [map_sum, smul_mul_smul_comm, map_smul, hb]
    conv_rhs => rw [← sum_coordinates F x, ← sum_coordinates F y]
    simp_rw [map_sum, map_smul, sigmaLin_basis, Finset.sum_mul_sum, Rat.smul_def]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring

/-- The ring map defined by images of the basis sends each basis element to its image. -/
theorem sigmaHom_basis (e : Fin F.dimension → ℂ) (unit prod) (k : Fin F.dimension) :
    sigmaHom F e unit prod (basis F k) = e k :=
  sigmaLin_basis F e k

/-- Every ring homomorphism is the combination of the images of the basis. -/
theorem ringHom_eq_sum (σ : F.K →+* ℂ) (x : F.K) :
    σ x = ∑ k, (F.coordinates x k : ℂ) * σ (basis F k) := by
  conv_lhs => rw [← sum_coordinates F x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast]

end Presentation

/-- The basis products of a matrix code are the codes of the products. -/
theorem productCode_matrixCode {q : ℕ} (P : Presentation q) {i j : ℕ}
    (hi : i < P.field.dimension) (hj : j < P.field.dimension) :
    ((matrixCode P).2.1.getD i []).getD j [] =
      valueCode P.field (basis P.field ⟨i, hi⟩ * basis P.field ⟨j, hj⟩) := by
  simp [matrixCode, List.getD_eq_getElem?_getD, hi, hj]

/-- The matrix code of a presentation has one coordinate per basis element of its field. -/
theorem degree_matrixCode {q : ℕ} (P : Presentation q) :
    (matrixCode P).1.length = P.field.dimension := valueCode_length _ _

/-- **The embedding equations at a presentation.** The atoms hold exactly
when the complex unknowns are the images of the coordinate basis under some
ring homomorphism `K →+* ℂ`. -/
theorem embedAtoms_iff {q : ℕ} (P : Presentation q) (y : ℕ → ℝ) :
    (∀ a ∈ embedAtoms (matrixCode P), Atom.Holds y a) ↔
      ∃ σ : P.field.K →+* ℂ, ∀ k : Fin P.field.dimension, σ (basis P.field k) = CP.unknown y k := by
  set F := P.field
  rw [embedAtoms_holds_iff, degree_matrixCode]
  have hu : (matrixCode P).1 = valueCode F 1 := rfl
  have hL0 : ∀ x : F.K, ((clearDen (valueCode F x)).1 : ℂ) ≠ 0 := fun x =>
    Nat.cast_ne_zero.2 (clearDen_pos (valueCode_den_pos F x)).ne'
  -- the two equations in plain form
  have unitIff : (CP.sub (CP.lin (clearDen (valueCode F 1)).2)
      (CP.int (clearDen (valueCode F 1)).1)).eval y = 0 ↔
        ∑ k, (F.coordinates 1 k : ℂ) * CP.unknown y k = 1 := by
    rw [CP.eval_sub, eval_lin_valueCode, CP.eval_int, sub_eq_zero]
    push_cast
    constructor
    · intro h; exact mul_left_cancel₀ (hL0 1) (h.trans (mul_one _).symm)
    · intro h; rw [h, mul_one]
  have prodIff : ∀ (i j : Fin F.dimension),
      (CP.sub (CP.mul (CP.int (clearDen (valueCode F (basis F i * basis F j))).1)
        (CP.mul (CP.var i) (CP.var j)))
        (CP.lin (clearDen (valueCode F (basis F i * basis F j))).2)).eval y = 0 ↔
        ∑ k, (F.coordinates (basis F i * basis F j) k : ℂ) * CP.unknown y k =
          CP.unknown y i * CP.unknown y j := by
    intro i j
    rw [CP.eval_sub, eval_lin_valueCode, CP.eval_mul, CP.eval_int, CP.eval_mul, CP.eval_var,
      CP.eval_var, sub_eq_zero]
    push_cast
    constructor
    · intro h; exact (mul_left_cancel₀ (hL0 _) h).symm
    · intro h; rw [h]
  constructor
  · rintro ⟨h1, h2⟩
    rw [hu, unitIff] at h1
    have h2' : ∀ i j : Fin F.dimension, ∑ k, (F.coordinates (basis F i * basis F j) k : ℂ) *
        CP.unknown y k = CP.unknown y i * CP.unknown y j := by
      intro i j
      have := h2 i i.isLt j j.isLt
      rw [productCode_matrixCode P i.isLt j.isLt] at this
      exact (prodIff i j).1 this
    exact ⟨sigmaHom F (fun k => CP.unknown y k) h1 h2', fun k => sigmaHom_basis F _ _ _ k⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨?_, fun i hi j hj => ?_⟩
    · rw [hu, unitIff]
      have := ringHom_eq_sum F σ 1
      rw [map_one] at this
      rw [this]
      exact Finset.sum_congr rfl fun k _ => by rw [hσ k]
    · rw [productCode_matrixCode P hi hj, prodIff ⟨i, hi⟩ ⟨j, hj⟩]
      have := ringHom_eq_sum F σ (basis F ⟨i, hi⟩ * basis F ⟨j, hj⟩)
      rw [map_mul, hσ, hσ] at this
      rw [this]
      exact Finset.sum_congr rfl fun k _ => by rw [hσ k]

/-! ### Re-embedding a presentation -/

section Reembed

variable (F : ExactFieldPresentation)

/-- Every complex image of an element of a number field is algebraic. -/
theorem isAlgebraic_ringHom (σ : F.K →+* ℂ) (x : F.K) : IsAlgebraic ℚ (σ x) := by
  have : FiniteDimensional ℚ F.K := LinearEquiv.finiteDimensional F.coordinates.symm
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom σ.toRatAlgHom

/-- The complex embedding of the algebraic numbers is injective. -/
theorem qbarComplexEmbedding_injective :
    Function.Injective SymPlGH.Bridge.qbarComplexEmbedding :=
  SymPlGH.Bridge.qbarComplexEmbedding.injective

/-- A preimage in `Qbar` of `σ x`. -/
noncomputable def qbarPre (σ : F.K →+* ℂ) (x : F.K) : PlanarCounting.Statement.Qbar :=
  Classical.choose (SymPlGH.Statement.qbarEmbed_surjective_on_algebraic
    SymPlGH.Bridge.qbarComplexEmbedding (σ x) (isAlgebraic_ringHom F σ x))

/-- The algebraic preimage of a complex embedding embeds back to it. -/
theorem qbar_qbarPre (σ : F.K →+* ℂ) (x : F.K) :
    SymPlGH.Bridge.qbarComplexEmbedding (qbarPre F σ x) = σ x :=
  Classical.choose_spec (SymPlGH.Statement.qbarEmbed_surjective_on_algebraic
    SymPlGH.Bridge.qbarComplexEmbedding (σ x) (isAlgebraic_ringHom F σ x))

/-- The embedding into `Qbar` lying over a given complex embedding. -/
noncomputable def reembedQbar (σ : F.K →+* ℂ) : F.K →+* Qbar where
  toFun := qbarPre F σ
  map_one' := qbarComplexEmbedding_injective (by rw [qbar_qbarPre, map_one, map_one])
  map_mul' x y := qbarComplexEmbedding_injective (by
    rw [qbar_qbarPre, map_mul, map_mul, qbar_qbarPre, qbar_qbarPre])
  map_zero' := qbarComplexEmbedding_injective (by rw [qbar_qbarPre, map_zero, map_zero])
  map_add' x y := qbarComplexEmbedding_injective (by
    rw [qbar_qbarPre, map_add, map_add, qbar_qbarPre, qbar_qbarPre])

/-- The reembedding into the algebraic numbers embeds back to the complex embedding. -/
theorem qbar_reembedQbar (σ : F.K →+* ℂ) (x : F.K) :
    SymPlGH.Bridge.qbarComplexEmbedding (reembedQbar F σ x) = σ x :=
  qbar_qbarPre F σ x

/-- The same field and coordinates, embedded so that the fixed complex
embedding is `σ`. -/
noncomputable def _root_.PlanarCounting.Statement.ExactFieldPresentation.reembed
    (σ : F.K →+* ℂ) : ExactFieldPresentation :=
  { F with intoQbar := reembedQbar F σ }

/-- The reembedded field has the chosen complex embedding. -/
theorem complexEmbedding_reembed (σ : F.K →+* ℂ) (x : F.K) :
    (F.reembed σ).complexEmbedding x = σ x :=
  qbar_reembedQbar F σ x

end Reembed

/-- A presentation with its field re-embedded. -/
noncomputable def _root_.SymPlGH.GHStatement.Presentation.reembed {q : ℕ} (P : Presentation q)
    (σ : P.field.K →+* ℂ) : Presentation q :=
  ⟨P.field.reembed σ, P.interaction⟩

/-- Reembedding does not change the matrix code. -/
theorem matrixCode_reembed {q : ℕ} (P : Presentation q) (σ : P.field.K →+* ℂ) :
    matrixCode (P.reembed σ) = matrixCode P := rfl

/-- Changing the complex embedding of a presentation does not change Turing hardness. -/
theorem isTuringHard_reembed {q : ℕ} (P : Presentation q) (σ : P.field.K →+* ℂ) :
    IsTuringHard (P.reembed σ) ↔ IsTuringHard P := Iff.rfl

/-- The reembedded presentation has the chosen embedding as complex embedding. -/
theorem complexEmbedding_presentation_reembed {q : ℕ} (P : Presentation q)
    (σ : P.field.K →+* ℂ) (x : P.field.K) :
    (P.reembed σ).field.complexEmbedding x = σ x :=
  complexEmbedding_reembed P.field σ x

end SymPlGH.Decision.Run
