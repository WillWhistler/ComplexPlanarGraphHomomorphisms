module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCapReadings

@[expose] public section

attribute [local simp] Function.swap

/-!
# One reading of a closed expression at every label, and the average over the labels

See Lemmas 17.19 and 17.24.

* **One map of code legs reads a closed expression at every label** (`exists_reading_of_relL`): over
  atoms with labelled frames, the routed map of the expression and the positions of its legs are chosen before the
  tuple of tags and the exterior label, and at every tuple and every label the labelled evaluation is the value of that
  map at the label, at the points of the tuple.
* **The loop average at a label** (`LoopAverage`): every ray-realized map of code legs has a
  ray-realized map whose value at the label `x₀` is the average over the labels of its values, at every point. With
  it the sum over the labels of the labelled evaluation of a closed expression is a scaled fibre reading at `x₀`
  (`sum_mem_scaled_of_loop`), with no comparison family and no hypothesis on closed values at different labels.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open SymPlGH.Problem.CaiChen
open Matrix
open scoped Matrix BigOperators

section Fibre

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {n : ℕ} {σ' : Fin n → ι} {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} {κ : P.K →+* ℂ}
  {e : Fin d ≃ Fin Dp} {sd : ℕ} [NeZero sd] {s : Fin n → ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **One map of code legs reads a closed expression over atoms with labelled frames at every label**:
the map and the positions of its legs do not depend on the tuple of tags nor on the exterior label. -/
theorem exists_reading_of_relL {O : CodeOps F} (hO : OpsLiteral C O) {A : Type} {inp out : A → List (Fin n)}
    {S : Set A} {k : ℕ}
    {M : (Fin k → Fin d) → ∀ a, Path J₀ (inp a) → Path J₀ (out a) →
      Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) P.K}
    {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (R : AtomRelL Φ C σ' P κ e s S k M W) (E : PExpr A inp out [] []) (hS : ∀ a ∈ PExpr.atoms E, a ∈ S) :
    ∃ (m : ℕ) (N : Mat F.dim (kWord (ι := ι) m) .empty) (hN : RReal N) (pos : Fin m → Fin k),
      ∀ (t : Fin k → Fin d) (x : J₀), κ (lvalB (M t) E (atLabel x, ()) (atLabel x, ())) =
        rval C x N hN.mem ((kIdx ι Dp m).symm (e ∘ t ∘ pos)) := by
  classical
  obtain ⟨M', hMr, hMd⟩ := routed_exists (C := C) Φ R.Ψ hO R.G R.G_real R.dec E
  have hU := hMr.comp (RReal.of_diagram (F := F) (.unitL (kWord (ι := ι) (legCountP R.legs E))))
  have hlt := posIdx_lt R.legs R.idx E fun a ha i => R.idx_lt a (hS a ha) i
  refine ⟨legCountP R.legs E, _, hU.adj, fun j => ⟨posIdx R.legs R.idx E j, hlt j⟩, fun t x => ?_⟩
  have hocc : occIdx R.legs (fun a => tagPointAt ι e t (R.idx a)) E =
      (kIdx ι Dp (legCountP R.legs E)).symm (e ∘ t ∘ fun j => ⟨posIdx R.legs R.idx E j, hlt j⟩) := by
    rw [occIdx_eq_kIdx (ι := ι) R.legs (fun r => e ((List.ofFn t).getD r 0)) R.idx
      (fun a => tagPointAt ι e t (R.idx a)) (fun a => rfl)]
    congr 1
    funext j
    simp only [Function.comp_apply]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hlt j), List.getElem_ofFn]
  rw [map_lvalB_closed_relL R E hS t x, lvalB_fibreΨ_closed, ← fvalL_occ Φ R.Ψ _ E, hocc]
  exact (closed_rval Φ (C := C) hMr hMd x _).symm

variable (C) in
/-- **The loop average at a label** (Lemma 17.19): every ray-realized map of code legs has a ray-realized map whose
value at `x₀` is, at every point, the average over the labels of the values of the first map. -/
def LoopAverage (x₀ : J₀) : Prop :=
  ∀ (m : ℕ) (N : Mat F.dim (kWord (ι := ι) m) .empty) (hN : RReal N),
    ∃ (N' : Mat F.dim (kWord (ι := ι) m) .empty) (hN' : RReal N'), ∀ w : PIdx Dp (kWord (ι := ι) m),
      rval C x₀ N' hN'.mem w = (Fintype.card J₀ : ℂ)⁻¹ * ∑ x : J₀, rval C x N hN.mem w

/-- **The sum over the labels of a closed expression over atoms with labelled frames is a scaled fibre reading at one
label**: with the loop average at `x₀`, no comparison family and no
label independence of closed values are needed. -/
theorem sum_mem_scaled_of_loop {O : CodeOps F} (hO : OpsLiteral C O) {A : Type} {inp out : A → List (Fin n)}
    {S : Set A} {k : ℕ}
    {M : (Fin k → Fin d) → ∀ a, Path J₀ (inp a) → Path J₀ (out a) →
      Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) P.K}
    {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (R : AtomRelL Φ C σ' P κ e s S k M W) (X : PExpr A inp out [] []) (hS : ∀ a ∈ PExpr.atoms X, a ∈ S)
    (x₀ : J₀) (hL : LoopAverage C x₀) :
    (fun t => ∑ x : J₀, lvalB (M t) X (atLabel x, ()) (atLabel x, ())) ∈
      (readingFamily C P κ e x₀ O hO).scaled.functions k := by
  obtain ⟨m, N, hN, pos, hread⟩ := exists_reading_of_relL hO R X hS
  obtain ⟨N', hN', hloop⟩ := hL m N hN
  have : Nonempty J₀ := ⟨x₀⟩
  have hJ : (Fintype.card J₀ : P.K) ≠ 0 := by
    intro h0
    have h1 := congrArg κ h0
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at h1
    exact Fintype.card_ne_zero h1
  refine ⟨(Fintype.card J₀ : P.K), hJ,
    fun t => (Fintype.card J₀ : P.K)⁻¹ * ∑ x : J₀, lvalB (M t) X (atLabel x, ()) (atLabel x, ()),
    ⟨m, N', hN', pos, fun t => ?_⟩, ?_⟩
  · rw [hloop, map_mul, map_inv₀, map_natCast, map_sum]
    simp only [hread]
  · funext t
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hJ, one_mul]

end Fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord
