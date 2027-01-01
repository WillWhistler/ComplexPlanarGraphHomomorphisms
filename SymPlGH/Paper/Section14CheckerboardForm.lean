module

public import SymPlGH.Even.Direct.Seed.SeedSiteDegree

/-!
# Lemma 14.3: the checkerboard form

An instance is an encoded two-sorted input `input : FieldedInput P` of a square presentation
`P` of order `q` (the matrix `C`, read in `ℂ` through the complex embedding of its field, and the
weights of the vertices, the products of the fields of their marks). Its plane rotation system
is the computed map of its graph (`publicBlockFaceMap`): the dart `2e + 1` of the edge `e` sits at
its left end and the dart `2e` at its right end, and the face permutation
(`faceRotation`, here `facePerm`) is the boundary walk of the faces. A chessboard colouring is a
colouring `shade` of the darts that is constant along every face and opposite on the two darts of
every edge (`IsChessboard`). The shaded dart of an edge orients it, the shaded face on its left;
the edge is *backward* when its shaded dart runs from its right end to its left end.

The corner projections are `P_x = e_x e_xᵀ` and `Q_y = (C̃ e_y)(C̃ e_y)^*` with `C̃ = C / √q`
(`cornerP`, `cornerQ`). A corner of a shaded face is a dart of its walk, at the vertex where the
dart starts; it carries `P_{ξ_v}` or `Q_{ξ_v}` according to the side of `v`
(`cornerProjection`). The trace of a shaded face is taken in the order of its walk
(`faceTrace`), and `cornerTraceSum` is the printed sum over the colourings `ξ`:
`Σ_ξ ∏_v w_v(ξ_v) ∏_{backward} C(ξ_u, ξ_v)² ∏_{f shaded} tr(∏_{c ∈ f} R_c)`.

* `checkerboardForm`: Lemma 14.3, `Z(G, w) = n^{|E|/2} · cornerTraceSum`, with `n^{|E|/2} = (√q)^{|E|}`,
  for every chessboard colouring, whenever the entries of `C` have absolute value one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.CheckerboardForm

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Source Matrix
open scoped BigOperators

/-! ### The corner projections and traces of rank-one products -/

section Corners

variable {q : ℕ}

/-- The corner projection of the left side at the colour `x`: `P_x = e_x e_xᵀ`. -/
def cornerP (x : Fin q) : Matrix (Fin q) (Fin q) ℂ :=
  vecMulVec (Pi.single x 1) (star (Pi.single x 1 : Fin q → ℂ))

/-- The column `C̃ e_y` of the normalized matrix `C̃ = C / √q`. -/
def unitColumn (C : Matrix (Fin q) (Fin q) ℂ) (y : Fin q) : Fin q → ℂ :=
  fun x => ((Real.sqrt q : ℝ) : ℂ)⁻¹ * C x y

/-- The corner projection of the right side at the colour `y`: `Q_y = (C̃ e_y)(C̃ e_y)^*`. -/
def cornerQ (C : Matrix (Fin q) (Fin q) ℂ) (y : Fin q) : Matrix (Fin q) (Fin q) ℂ :=
  vecMulVec (unitColumn C y) (star (unitColumn C y))

/-- The product of the rank-one matrices `v_0 v_0^* ⋯ v_{p-1} v_{p-1}^*` is the product of the
consecutive pairings times `v_0 v_{p-1}^*`. -/
theorem prod_vecMulVec_range (v : ℕ → Fin q → ℂ) :
    ∀ p : ℕ, ((List.range (p + 1)).map fun i => vecMulVec (v i) (star (v i))).prod =
      (∏ i ∈ Finset.range p, (star (v i) ⬝ᵥ v (i + 1))) • vecMulVec (v 0) (star (v p))
  | 0 => by simp
  | p + 1 => by
      rw [List.range_succ, List.map_append, List.prod_append, prod_vecMulVec_range v p]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [Matrix.smul_mul, vecMulVec_mul_vecMulVec, Finset.prod_range_succ, mul_smul]
      congr 1
      ext a b
      simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
      ring

/-- **The trace of a cycle of rank-one projections**: if `v p = v 0` then
`tr(v_0 v_0^* ⋯ v_{p-1} v_{p-1}^*) = ∏_{i < p} ⟨v_i, v_{i+1}⟩`. -/
theorem trace_prod_vecMulVec_cycle (v : ℕ → Fin q → ℂ) (p : ℕ) (hp : 0 < p) (cycle : v p = v 0) :
    trace ((List.range p).map fun i => vecMulVec (v i) (star (v i))).prod =
      ∏ i ∈ Finset.range p, (star (v i) ⬝ᵥ v (i + 1)) := by
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  rw [prod_vecMulVec_range v p, trace_smul, trace_vecMulVec, Finset.prod_range_succ, cycle, smul_eq_mul]
  congr 1
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Corners

/-! ### The rotation system of an instance -/

section Map

variable (G : PlaneInput)

/-- The darts of the computed map of the graph. -/
abbrev Dart := Fin (publicBlockFaceMap G).dartCount

theorem map_wellFormed : (publicBlockFaceMap G).WellFormed :=
  (G.toOrdinaryInput.val.computedMap_isPlanar (Classical.choose G.toOrdinaryInput.property)
    (Classical.choose_spec G.toOrdinaryInput.property)).1

theorem faceRotation_bijective : Function.Bijective (publicBlockFaceMap G).faceRotation :=
  (map_wellFormed G).1.comp (map_wellFormed G).2.1.bijective

/-- The boundary walk of the faces: the face permutation of the computed map. -/
def facePerm : Equiv.Perm (Dart G) := Equiv.ofBijective _ (faceRotation_bijective G)

/-- The faces: the cycles of the face permutation. -/
abbrev Face := Quotient (Equiv.Perm.SameCycle.setoid (facePerm G))

/-- The length of the boundary walk of the face of a dart. -/
def walkLength (d : Dart G) : ℕ := Function.minimalPeriod (facePerm G) d

/-- A chessboard colouring of the faces, read on the darts: constant along every face, opposite
on the two darts of every edge. -/
def IsChessboard (shade : Dart G → Bool) : Prop :=
  (∀ d, shade (facePerm G d) = shade d) ∧ ∀ e, shade (leftEndDart G e) = !shade (rightEndDart G e)

theorem walkLength_pos (d : Dart G) : 0 < walkLength G d := by
  have periodic : Function.IsPeriodicPt (facePerm G) (orderOf (facePerm G)) d := by
    change (facePerm G)^[orderOf (facePerm G)] d = d
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
    rfl
  exact periodic.minimalPeriod_pos (orderOf_pos _)

end Map

/-! ### The corner-trace sum -/

section Sum

variable {q : ℕ} {P : Presentation q q}

/-- The matrix `C` of the instance, read in `ℂ`. -/
def entryMatrix (P : Presentation q q) : Matrix (Fin q) (Fin q) ℂ :=
  fun x y => P.field.complexEmbedding (P.block x y)

/-- The corner projection at a dart: `P_{ξ_v}` or `Q_{ξ_v}` for the vertex `v` where the dart starts,
according to its side. -/
def cornerProjection (P : Presentation q q) (G : PlaneInput) (ξL : Fin G.val.leftVertices → Fin q)
    (ξR : Fin G.val.rightVertices → Fin q) (d : Dart G) : Matrix (Fin q) (Fin q) ℂ :=
  (publicBlockFaceHost G d).elim (fun v => cornerP (ξL v)) (fun v => cornerQ (entryMatrix P) (ξR v))

/-- The trace of a face, the product of the corner projections taken in the order of its boundary
walk from the dart `d`. -/
def faceTrace (P : Presentation q q) (G : PlaneInput) (ξL : Fin G.val.leftVertices → Fin q)
    (ξR : Fin G.val.rightVertices → Fin q) (d : Dart G) : ℂ :=
  trace ((List.range (walkLength G d)).map fun i => cornerProjection P G ξL ξR ((facePerm G ^ i) d)).prod

/-- The weight of a left vertex: the product of the fields of its marks. -/
def leftWeight (input : FieldedInput P) (v : Fin input.graph.val.leftVertices) (x : Fin q) : ℂ :=
  P.field.complexEmbedding (((input.leftMarks v).map fun label => P.leftFields.get label x).prod)

/-- The weight of a right vertex: the product of the fields of its marks. -/
def rightWeight (input : FieldedInput P) (v : Fin input.graph.val.rightVertices) (y : Fin q) : ℂ :=
  P.field.complexEmbedding (((input.rightMarks v).map fun label => P.rightFields.get label y).prod)

/-- The left end of an edge. -/
def leftEnd (G : PlaneInput) (e : Fin G.val.edges.length) : Fin G.val.leftVertices :=
  ⟨(G.val.edges.get e).1, ((Classical.choose G.property) e).1⟩

/-- The right end of an edge. -/
def rightEnd (G : PlaneInput) (e : Fin G.val.edges.length) : Fin G.val.rightVertices :=
  ⟨(G.val.edges.get e).2, ((Classical.choose G.property) e).2⟩

/-- **The corner-trace sum** of an instance with a chessboard colouring `shade`:
`Σ_ξ ∏_v w_v(ξ_v) ∏_{uv backward} C(ξ_u, ξ_v)² ∏_{f shaded} tr(∏_{c a corner of f} R_c)`, the
edge `uv` written with its left end first, the trace of each shaded face read along its walk. -/
def cornerTraceSum (input : FieldedInput P) (shade : Dart input.graph → Bool) : ℂ :=
  ∑ ξL : Fin input.graph.val.leftVertices → Fin q, ∑ ξR : Fin input.graph.val.rightVertices → Fin q,
    ((∏ v, leftWeight input v (ξL v)) * ∏ v, rightWeight input v (ξR v)) *
    (∏ e : Fin input.graph.val.edges.length,
      if shade (rightEndDart input.graph e) then
        entryMatrix P (ξL (leftEnd input.graph e)) (ξR (rightEnd input.graph e)) ^ 2 else 1) *
    ∏ f : Face input.graph,
      if shade f.out then faceTrace P input.graph ξL ξR f.out else 1

end Sum

/-! ### The proof -/

section Proof

variable (G : PlaneInput)

theorem shade_pow {shade : Dart G → Bool} (chess : IsChessboard G shade) (d : Dart G) :
    ∀ i : ℕ, shade ((facePerm G ^ i) d) = shade d
  | 0 => rfl
  | i + 1 => by rw [pow_succ', Equiv.Perm.mul_apply, chess.1, shade_pow chess d i]

/-- The darts are the points of the walks of the faces, each once. -/
def walkEquiv : (Σ f : Face G, Fin (walkLength G f.out)) ≃ Dart G :=
  Equiv.ofBijective (fun s => (facePerm G ^ s.2.val) s.1.out) (by
    constructor
    · rintro ⟨f, i⟩ ⟨f', i'⟩ h
      simp only at h
      have same : f = f' := by
        rw [← Quotient.out_eq f, ← Quotient.out_eq f']
        apply Quotient.sound
        change (facePerm G).SameCycle f.out f'.out
        have h₁ : (facePerm G).SameCycle f.out ((facePerm G ^ i.val) f.out) := ⟨i.val, by simp⟩
        have h₂ : (facePerm G).SameCycle f'.out ((facePerm G ^ i'.val) f'.out) := ⟨i'.val, by simp⟩
        rw [h] at h₁
        exact h₁.trans h₂.symm
      subst same
      have hi : (facePerm G)^[i.val] f.out = (facePerm G)^[i'.val] f.out := by
        rw [Equiv.Perm.iterate_eq_pow, Equiv.Perm.iterate_eq_pow]
        exact h
      have := Function.iterate_injOn_Iio_minimalPeriod (f := facePerm G) (x := f.out)
        (Set.mem_Iio.mpr i.isLt) (Set.mem_Iio.mpr i'.isLt) hi
      rw [Fin.ext (show i.val = i'.val from this)]
    · intro d
      let f : Face G := ⟦d⟧
      have rel : (facePerm G).SameCycle f.out d := Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid _) d
      obtain ⟨k, -, hk⟩ := rel.exists_pow_eq'
      refine ⟨⟨f, ⟨k % walkLength G f.out, Nat.mod_lt _ (walkLength_pos G f.out)⟩⟩, ?_⟩
      change (facePerm G ^ (k % walkLength G f.out)) f.out = d
      rw [← Equiv.Perm.iterate_eq_pow, walkLength, Function.iterate_mod_minimalPeriod_eq,
        Equiv.Perm.iterate_eq_pow, hk])

/-- A product over the darts is the product over the faces of the products along their walks. -/
theorem prod_faces_walks (g : Dart G → ℂ) :
    ∏ f : Face G, ∏ i ∈ Finset.range (walkLength G f.out), g ((facePerm G ^ i) f.out) = ∏ d, g d := by
  rw [← Equiv.prod_comp (walkEquiv G) g, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [← Fin.prod_univ_eq_prod_range (fun i => g ((facePerm G ^ i) f.out))]
  rfl

theorem left_odd (e : Fin G.val.edges.length) : (leftEndDart G e).val % 2 = 1 := by
  simp [leftEndDart]

theorem right_even (e : Fin G.val.edges.length) : ¬ (rightEndDart G e).val % 2 = 1 := by
  simp [rightEndDart]

/-- The darts are the two ends of the edges. -/
def endEquiv : Fin G.val.edges.length × Bool ≃ Dart G :=
  Equiv.ofBijective (fun p => if p.2 then leftEndDart G p.1 else rightEndDart G p.1) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨e, b⟩ ⟨e', b'⟩ h
      cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte, Fin.ext_iff, leftEndDart,
        rightEndDart] at h <;> first | (have : e = e' := Fin.ext (by omega); subst this; rfl) | omega
    · rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
        dartCount_publicBlockFaceMap]
      ring)

theorem host_left (e : Fin G.val.edges.length) :
    publicBlockFaceHost G (leftEndDart G e) = Sum.inl (leftEnd G e) ∧
      publicBlockFaceHost G (facePerm G (leftEndDart G e)) = Sum.inr (rightEnd G e) := by
  have h := publicBlockFaceHosts_endpoints G (leftEndDart G e)
  simp only [left_odd, ↓reduceIte, edge_leftEndDart] at h
  exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩

theorem host_right (e : Fin G.val.edges.length) :
    publicBlockFaceHost G (rightEndDart G e) = Sum.inr (rightEnd G e) ∧
      publicBlockFaceHost G (facePerm G (rightEndDart G e)) = Sum.inl (leftEnd G e) := by
  have h := publicBlockFaceHosts_endpoints G (rightEndDart G e)
  simp only [right_even, ↓reduceIte, edge_rightEndDart] at h
  exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩

variable {q : ℕ} {P : Presentation q q}

/-- The vector of the corner at a dart: `e_{ξ_v}` or `C̃ e_{ξ_v}`. -/
def cornerVector (P : Presentation q q) (ξL : Fin G.val.leftVertices → Fin q)
    (ξR : Fin G.val.rightVertices → Fin q) (d : Dart G) : Fin q → ℂ :=
  (publicBlockFaceHost G d).elim (fun v => Pi.single (ξL v) 1) (fun v => unitColumn (entryMatrix P) (ξR v))

theorem cornerProjection_eq (ξL : Fin G.val.leftVertices → Fin q) (ξR : Fin G.val.rightVertices → Fin q)
    (d : Dart G) :
    cornerProjection P G ξL ξR d =
      vecMulVec (cornerVector G P ξL ξR d) (star (cornerVector G P ξL ξR d)) := by
  unfold cornerProjection cornerVector
  cases publicBlockFaceHost G d <;> rfl

theorem faceTrace_eq (ξL : Fin G.val.leftVertices → Fin q) (ξR : Fin G.val.rightVertices → Fin q)
    (d : Dart G) :
    faceTrace P G ξL ξR d = ∏ i ∈ Finset.range (walkLength G d),
      (star (cornerVector G P ξL ξR ((facePerm G ^ i) d)) ⬝ᵥ
        cornerVector G P ξL ξR (facePerm G ((facePerm G ^ i) d))) := by
  unfold faceTrace
  simp only [cornerProjection_eq]
  rw [trace_prod_vecMulVec_cycle (fun i => cornerVector G P ξL ξR ((facePerm G ^ i) d)) _
    (walkLength_pos G d)]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_succ', Equiv.Perm.mul_apply]
  · simp only [pow_zero, Equiv.Perm.one_apply]
    congr 1
    rw [← Equiv.Perm.iterate_eq_pow]
    exact Function.iterate_minimalPeriod

theorem star_single_dot (x : Fin q) (w : Fin q → ℂ) : star (Pi.single x 1 : Fin q → ℂ) ⬝ᵥ w = w x := by
  rw [dotProduct]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem star_dot_single (w : Fin q → ℂ) (x : Fin q) : star w ⬝ᵥ (Pi.single x 1 : Fin q → ℂ) = star (w x) := by
  rw [dotProduct]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

end Proof

variable {q : ℕ} {P : Presentation q q}

theorem faces_eq (G : PlaneInput) (unit : ∀ x y, ‖P.field.complexEmbedding (P.block x y)‖ = 1)
    (shade : Dart G → Bool) (chess : IsChessboard G shade)
    (ξL : Fin G.val.leftVertices → Fin q) (ξR : Fin G.val.rightVertices → Fin q) :
    (∏ e : Fin G.val.edges.length,
      if shade (rightEndDart G e) then entryMatrix P (ξL (leftEnd G e)) (ξR (rightEnd G e)) ^ 2 else 1) *
    (∏ f : Face G, if shade f.out then faceTrace P G ξL ξR f.out else 1) =
    ∏ e : Fin G.val.edges.length,
      ((Real.sqrt q : ℝ) : ℂ)⁻¹ * entryMatrix P (ξL (leftEnd G e)) (ξR (rightEnd G e)) := by
  classical
  let g : Dart G → ℂ := fun d => if shade d then
    star (cornerVector G P ξL ξR d) ⬝ᵥ cornerVector G P ξL ξR (facePerm G d) else 1
  have traces : (∏ f : Face G, if shade f.out then faceTrace P G ξL ξR f.out else 1) = ∏ d, g d := by
    rw [← prod_faces_walks G g]
    refine Finset.prod_congr rfl fun f _ => ?_
    by_cases hf : shade f.out
    · rw [ite_eq_left hf, faceTrace_eq G ξL ξR f.out]
      refine Finset.prod_congr rfl fun i _ => ?_
      have : shade ((facePerm G ^ i) f.out) = true := (shade_pow G chess f.out i).trans hf
      simp only [g, this, ↓reduceIte]
    · rw [ite_eq_right hf]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      have : ¬ shade ((facePerm G ^ i) f.out) = true := by rw [shade_pow G chess f.out i]; exact hf
      simp [g, this]
  rw [traces, ← Equiv.prod_comp (endEquiv G) g, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Fintype.prod_bool]
  have eT : (endEquiv G) (e, true) = leftEndDart G e := rfl
  have eF : (endEquiv G) (e, false) = rightEndDart G e := rfl
  rw [eT, eF]
  obtain ⟨hl₁, hl₂⟩ := host_left G e
  obtain ⟨hr₁, hr₂⟩ := host_right G e
  set c := entryMatrix P (ξL (leftEnd G e)) (ξR (rightEnd G e)) with hc
  set s : ℂ := ((Real.sqrt q : ℝ) : ℂ) with hs
  have sStar : star s = s := Complex.conj_ofReal _
  have unitE : star c * c = 1 := by
    have h := unit (ξL (leftEnd G e)) (ξR (rightEnd G e))
    rw [mul_comm]
    have := Complex.mul_conj' c
    rw [show ‖c‖ = 1 from h] at this
    simpa using this
  have vl : cornerVector G P ξL ξR (leftEndDart G e) = Pi.single (ξL (leftEnd G e)) 1 := by
    simp only [cornerVector, hl₁, Sum.elim_inl]
  have vl' : cornerVector G P ξL ξR (facePerm G (leftEndDart G e)) =
      unitColumn (entryMatrix P) (ξR (rightEnd G e)) := by
    simp only [cornerVector, hl₂, Sum.elim_inr]
  have vr : cornerVector G P ξL ξR (rightEndDart G e) = unitColumn (entryMatrix P) (ξR (rightEnd G e)) := by
    simp only [cornerVector, hr₁, Sum.elim_inr]
  have vr' : cornerVector G P ξL ξR (facePerm G (rightEndDart G e)) = Pi.single (ξL (leftEnd G e)) 1 := by
    simp only [cornerVector, hr₂, Sum.elim_inl]
  have forward : star (cornerVector G P ξL ξR (leftEndDart G e)) ⬝ᵥ
      cornerVector G P ξL ξR (facePerm G (leftEndDart G e)) = s⁻¹ * c := by
    rw [vl, vl', star_single_dot]
    rfl
  have backward : star (cornerVector G P ξL ξR (rightEndDart G e)) ⬝ᵥ
      cornerVector G P ξL ξR (facePerm G (rightEndDart G e)) = s⁻¹ * star c := by
    rw [vr, vr', star_dot_single]
    change star (s⁻¹ * c) = _
    rw [star_mul', star_inv₀, sStar]
  simp only [g]
  rw [chess.2 e]
  cases hsh : shade (rightEndDart G e)
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, one_mul, mul_one, forward]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, backward]
    linear_combination (s⁻¹ * c) * unitE

theorem powScale_prod (G : PlaneInput) (ξL : Fin G.val.leftVertices → Fin q)
    (ξR : Fin G.val.rightVertices → Fin q) :
    ((Real.sqrt q : ℝ) : ℂ) ^ G.val.edges.length * ∏ e : Fin G.val.edges.length,
      ((Real.sqrt q : ℝ) : ℂ)⁻¹ * entryMatrix P (ξL (leftEnd G e)) (ξR (rightEnd G e)) =
        ∏ e : Fin G.val.edges.length, entryMatrix P (ξL (leftEnd G e)) (ξR (rightEnd G e)) := by
  have powProd : ((Real.sqrt q : ℝ) : ℂ) ^ G.val.edges.length =
      ∏ _e : Fin G.val.edges.length, ((Real.sqrt q : ℝ) : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [powProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  have qPos : 0 < q := Fin.pos (ξL (leftEnd G e))
  have sNonzero : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr qPos)).ne'
  rw [← mul_assoc, mul_inv_cancel₀ sNonzero, one_mul]

/-- **Lemma 14.3** (the checkerboard form): for an instance `(G, w)` of a matrix `C` whose entries
have absolute value one and a chessboard colouring of its plane rotation system,
`Z(G, w) = n^{|E|/2} Σ_ξ ∏_v w_v(ξ_v) ∏_{uv backward} C(ξ_u, ξ_v)² ∏_{f shaded} tr(∏_c R_c)`,
with `n^{|E|/2} = (√q)^{|E|}` and the traces taken along the boundary walks of the shaded faces. -/
theorem checkerboardForm (input : FieldedInput P)
    (unit : ∀ x y, ‖P.field.complexEmbedding (P.block x y)‖ = 1)
    (shade : Dart input.graph → Bool) (chess : IsChessboard input.graph shade) :
    P.field.complexEmbedding (fieldedValue P input) =
      ((Real.sqrt q : ℝ) : ℂ) ^ input.graph.val.edges.length * cornerTraceSum input shade := by
  classical
  rw [cornerTraceSum, Finset.mul_sum]
  unfold fieldedValue
  simp only [map_sum]
  refine Finset.sum_congr rfl fun ξL _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξR _ => ?_
  rw [mul_assoc _ (∏ e : Fin input.graph.val.edges.length, _), faces_eq input.graph unit shade chess ξL ξR,
    map_mul, map_mul, map_prod, map_prod, map_prod]
  rw [show ∀ W X : ℂ, ((Real.sqrt q : ℝ) : ℂ) ^ input.graph.val.edges.length * (W * X) =
      W * (((Real.sqrt q : ℝ) : ℂ) ^ input.graph.val.edges.length * X) from fun W X => by ring,
    powScale_prod input.graph ξL ξR]
  change (∏ e : Fin input.graph.val.edges.length, entryMatrix P (ξL (leftEnd input.graph e))
      (ξR (rightEnd input.graph e))) *
      (∏ v, leftWeight input v (ξL v)) * (∏ v, rightWeight input v (ξR v)) = _
  ring

end SymPlGH.Paper.CheckerboardForm
