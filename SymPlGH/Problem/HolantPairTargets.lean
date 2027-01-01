module

public import SymPlGH.Problem.HolantRootedTargets
public import SymPlGH.Problem.Rooted.RootedPairClass

/-!
# The value of a gate network with two roots tied to chosen variables

Section 32, for a cabled variable pinned on two strands.
The gate network of a code with two free roots `0` and `1`
(`pairRootNetworkBy`): the root `0` is joined by an edge of label `t₀` to a
chosen variable `tgt₀ part` of every part of the code, and the root `1` by an
edge of label `t₁` to a chosen variable `tgt₁ part`. With the drawn templates of
a palette and the two roots pinned at the colours `c₀`, `c₁`, the value is the
sum over assignments of the product of the two families of ties and the row
values (`pairValue_targets`). Pinning two base vertices of a gate network is a
pair of unaries at these vertices (`sum_pinned2_compile`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HolantNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork SymPlGH.OrderedGateFamily SymPlGH.Statement Fisher
open SymPlGH.IsingAmbient PlanarHom.GraphComponentCode
open scoped Classical BigOperators

/-- **Pinning two base vertices of a gate network.** -/
theorem sum_pinned2_compile {C R : Type} [Fintype C] [CommSemiring R] {bt : ℕ} (ts : List Template)
    (htsV : ∀ t ∈ ts, t.code.Valid bt 2) (htsU : ∀ t ∈ ts, t.unaries = []) (M : Fin bt → Matrix C C R)
    (base : MixedCode) (gates : List Gate) (hbase : base.Valid bt 0)
    (hgates : ∀ a ∈ gates, a.Valid ts base.vertices) (v₀ v₁ : ℕ) (hv₀ : v₀ < base.vertices)
    (hv₁ : v₁ < base.vertices) (c₀ c₁ : C) :
    (∑ σ : Fin (compile ts ⟨base, gates⟩).vertices → C,
        if σ ⟨v₀, by rw [compile_vertices]; omega⟩ = c₀ ∧ σ ⟨v₁, by rw [compile_vertices]; omega⟩ = c₁ then
          binaryWeight (compile ts ⟨base, gates⟩) M σ else 0) =
      ∑ σ : Fin base.vertices → C, if σ ⟨v₀, hv₀⟩ = c₀ ∧ σ ⟨v₁, hv₁⟩ = c₁ then
        binaryWeight base M σ * (gates.map (gateFactor ts M Fin.elim0 base.vertices σ)).prod else 0 := by
  let U : Fin 2 → C → R := fun j x => if x = ![c₀, c₁] j then 1 else 0
  let base' : MixedCode := ⟨base.vertices, base.edges, [(v₀, 0), (v₁, 1)]⟩
  have hbase' : base'.Valid bt 2 := ⟨hbase.1, by
    intro u hu
    simp only [base', List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨hv₀, by norm_num⟩
    · exact ⟨hv₁, by norm_num⟩⟩
  have key := sum_factor_compile ts htsV M U base.vertices base' gates hbase' le_rfl hgates
  rw [compile_with_unaries ts htsU base gates (fun a ha => (hgates a ha).1) _] at key
  simp only [restrictColor_refl] at key
  have lhs : ∀ σ : Fin (compile ts ⟨base, gates⟩).vertices → C,
      factor ⟨(compile ts ⟨base, gates⟩).vertices, (compile ts ⟨base, gates⟩).edges,
          [(v₀, 0), (v₁, 1)]⟩ M U σ =
        if σ ⟨v₀, by rw [compile_vertices]; omega⟩ = c₀ ∧ σ ⟨v₁, by rw [compile_vertices]; omega⟩ = c₁ then
          binaryWeight (compile ts ⟨base, gates⟩) M σ else 0 := by
    intro σ
    have hlt₀ : v₀ < (compile ts ⟨base, gates⟩).vertices := by rw [compile_vertices]; omega
    have hlt₁ : v₁ < (compile ts ⟨base, gates⟩).vertices := by rw [compile_vertices]; omega
    simp only [factor, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, unaryValue,
      hlt₀, hlt₁, Nat.zero_lt_two, Nat.one_lt_two, and_self, ↓reduceDIte, U, binaryWeight]
    simp only [Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one]
    by_cases a₀ : σ ⟨v₀, hlt₀⟩ = c₀ <;> by_cases a₁ : σ ⟨v₁, hlt₁⟩ = c₁ <;> simp [a₀, a₁]
  have rhs : ∀ σ : Fin base.vertices → C,
      factor base' M U σ * (gates.map (gateFactor ts M U base.vertices σ)).prod =
        if σ ⟨v₀, hv₀⟩ = c₀ ∧ σ ⟨v₁, hv₁⟩ = c₁ then
          binaryWeight base M σ * (gates.map (gateFactor ts M Fin.elim0 base.vertices σ)).prod else 0 := by
    intro σ
    have hg : gates.map (gateFactor ts M U base.vertices σ) = gates.map (gateFactor ts M Fin.elim0 base.vertices σ) :=
      List.map_congr_left fun a _ => gateFactor_unaries ts htsU M U _ σ a
    rw [hg]
    simp only [factor, base', List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, unaryValue,
      hv₀, hv₁, Nat.zero_lt_two, Nat.one_lt_two, and_self, ↓reduceDIte, U, binaryWeight]
    simp only [Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one]
    by_cases a₀ : σ ⟨v₀, hv₀⟩ = c₀ <;> by_cases a₁ : σ ⟨v₁, hv₁⟩ = c₁ <;> simp [a₀, a₁]
  simp only [lhs, rhs] at key
  exact key


/-- Edges of label `t₀` from the root `0` to the variable `tgt₀ part`, and of
label `t₁` from the root `1` to the variable `tgt₁ part`, of every part. -/
def pairRootEdgesBy (t₀ t₁ : ℕ) (tgt₀ tgt₁ : List ℕ → ℕ) (code : RawCode) : List (ℕ × ℕ × ℕ) :=
  (parts (variableGraph code)).map (fun part => (0, 2 + tgt₀ part, t₀)) ++
    (parts (variableGraph code)).map (fun part => (1, 2 + tgt₁ part, t₁))

/-- **The gate network with the two free roots `0`, `1` and their ties.** -/
abbrev pairRootNetworkBy (L t₀ t₁ : ℕ) (tgt₀ tgt₁ : List ℕ → ℕ) (code : RawCode) : Network :=
  network L 2 (pairRootEdgesBy t₀ t₁ tgt₀ tgt₁ code) code

/-- The paired root edges are valid. -/
theorem pairRootEdgesBy_valid {b : ℕ} (code : RawCode) (t₀ t₁ : ℕ) (ht₀ : t₀ < b) (ht₁ : t₁ < b)
    {tgt₀ tgt₁ : List ℕ → ℕ} (h₀ : TargetIn code tgt₀) (h₁ : TargetIn code tgt₁) :
    ∀ x ∈ pairRootEdgesBy t₀ t₁ tgt₀ tgt₁ code,
      x.1 < 2 + code.edgeCount ∧ x.2.1 < 2 + code.edgeCount ∧ x.2.2 < b := by
  intro x hx
  simp only [pairRootEdgesBy, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨part, hp, rfl⟩ | ⟨part, hp, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    exact ⟨by omega, by have := target_lt h₀ ⟨j, hj⟩; simp at this ⊢; omega, ht₀⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    exact ⟨by omega, by have := target_lt h₁ ⟨j, hj⟩; simp at this ⊢; omega, ht₁⟩

section Pair

variable {A K C : Type} [CommSemiring A] [Field K] [Fintype C] {d b : ℕ}
variable {ι : A →+* K} {M : Fin b → Matrix C C K} {colour : Fin d ≃ C} {pal : Palette A d}
variable {drawLeft : ∀ i : Fin pal.left.length, BinaryDrawing ι M colour (pal.left.get i)}
variable {drawRight : ∀ i : Fin pal.right.length, BinaryDrawing ι M colour (pal.right.get i)}
variable {tie : Fin b} (bt₀ bt₁ : Fin b)

/-- With two roots, the gate factor of a left row is its left row value. -/
theorem drawn_left_gateFactor₂ (code : RawCode) (well : code.WellFormed pal) (tieId : M tie = 1)
    (shared : ℕ) (σ : Fin shared → C) (row : Row code.edgeCount) (hrow : row ∈ code.left)
    (hv : (rowGate 0 2 row).Valid (templates (drawnFamily pal drawLeft drawRight tie)) shared)
    (hsh : ∀ x : Fin code.edgeCount, 2 + x.val < shared) :
    gateFactor (templates (drawnFamily pal drawLeft drawRight tie)) M Fin.elim0 shared σ (rowGate 0 2 row) =
      ι (rowValue pal.left (fun x => colour.symm (σ ⟨2 + x.val, hsh x⟩)) row) := by
  obtain ⟨hlab, hlen⟩ := well.1 row hrow
  let i : Fin pal.left.length := ⟨row.label, hlab⟩
  rw [gateFactor_rowGate _ shared σ 0 2 row _ _ (drawn_ht_left code row hlab) hv hlen]
  refine (DrawnTemplate.templateSignature_stemmed _ _ _ _ M tieId _).trans ?_
  refine Eq.trans ?_ (congrArg ι (rowValue_eq pal.left _ row hlab hlen)).symm
  refine Eq.trans ?_ ((drawLeft i).value _).symm
  congr 1
  funext j
  change _ = colour (colour.symm _)
  rw [Equiv.apply_symm_apply]

/-- With two roots, the gate factor of a right row is its right row value. -/
theorem drawn_right_gateFactor₂ (code : RawCode) (well : code.WellFormed pal)
    (shared : ℕ) (σ : Fin shared → C) (row : Row code.edgeCount) (hrow : row ∈ code.right)
    (hv : (rowGate pal.left.length 2 row).Valid (templates (drawnFamily pal drawLeft drawRight tie)) shared)
    (hsh : ∀ x : Fin code.edgeCount, 2 + x.val < shared) :
    gateFactor (templates (drawnFamily pal drawLeft drawRight tie)) M Fin.elim0 shared σ
        (rowGate pal.left.length 2 row) =
      ι (rowValue pal.right (fun x => colour.symm (σ ⟨2 + x.val, hsh x⟩)) row) := by
  obtain ⟨hlab, hlen⟩ := well.2.1 row hrow
  let i : Fin pal.right.length := ⟨row.label, hlab⟩
  rw [gateFactor_rowGate _ shared σ _ 2 row _ _ (drawn_ht_right code row hlab) hv hlen]
  refine (DrawnTemplate.templateSignature_ofDrawing _ _ _ M _).trans ?_
  refine Eq.trans ?_ (congrArg ι (rowValue_eq pal.right _ row hlab hlen)).symm
  refine Eq.trans ?_ ((drawRight i).value _).symm
  congr 1
  funext j
  change _ = colour (colour.symm _)
  rw [Equiv.apply_symm_apply]

/-- **The value of the drawn gate network with two roots tied to chosen
variables**, the roots pinned at `c₀` and `c₁`. -/
theorem pairValue_targets (code : RawCode) (well : code.WellFormed pal) (tieId : M tie = 1)
    {tgt₀ tgt₁ : List ℕ → ℕ} (h₀ : TargetIn code tgt₀) (h₁ : TargetIn code tgt₁) (c₀ c₁ : C) :
    MixedRootedPair.rootedPairValue M id id (c₀, c₁) ((0, 1), compile (templates (drawnFamily pal drawLeft drawRight tie))
        (pairRootNetworkBy pal.left.length bt₀.val bt₁.val tgt₀ tgt₁ code)) =
      ∑ a : Fin code.edgeCount → Fin d,
        (((parts (variableGraph code)).map (targetTie M bt₀ colour c₀ tgt₀ a)).prod *
          ((parts (variableGraph code)).map (targetTie M bt₁ colour c₁ tgt₁ a)).prod) *
        ι ((code.left.map (rowValue pal.left a)).prod * (code.right.map (rowValue pal.right a)).prod) := by
  let T := drawnFamily pal drawLeft drawRight tie
  let w := pairRootNetworkBy pal.left.length bt₀.val bt₁.val tgt₀ tgt₁ code
  have valid : w.Valid (templates T) b 0 :=
    network_valid _ _ 2 (pairRootEdgesBy bt₀.val bt₁.val tgt₀ tgt₁ code) code (fits_of_wellFormed pal code well)
      (pairRootEdgesBy_valid code bt₀.val bt₁.val bt₀.isLt bt₁.isLt h₀ h₁)
  have htsU : ∀ t ∈ templates T, t.unaries = [] := by
    intro t ht
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
    rfl
  have htsV : ∀ t ∈ templates T, t.code.Valid b 2 := by
    intro t ht
    have h1 : t.code.Valid b 1 := by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
      exact ofColoredFinGraph_valid _ _
    refine ⟨h1.1, fun u hu => ?_⟩
    have : t.code.unaries = [] := htsU t ht
    rw [this] at hu
    exact absurd hu List.not_mem_nil
  have hc : 2 ≤ (compile (templates T) w).vertices :=
    le_trans (show 2 ≤ 2 + code.edgeCount by omega) (by rw [compile_vertices]; exact Nat.le_add_right _ _)
  have hV : 0 < (compile (templates T) w).vertices ∧ 1 < (compile (templates T) w).vertices :=
    ⟨by omega, by omega⟩
  unfold MixedRootedPair.rootedPairValue
  rw [dite_eq_left_of_eq_true (eq_true hV)]
  unfold MixedRootedPair.atPair
  simp only [id]
  rw [sum_pinned2_compile (templates T) htsV htsU M w.base w.gates valid.1 valid.2.2 0 1 (by show 0 < 2 + code.edgeCount; omega)
    (by show 1 < 2 + code.edgeCount; omega)
    c₀ c₁]
  rw [← Finset.sum_filter]
  have hsh : ∀ e : Fin code.edgeCount, 2 + e.val < w.base.vertices := fun e => by
    show 2 + e.val < 2 + code.edgeCount; omega
  let ext : (Fin code.edgeCount → Fin d) → Fin w.base.vertices → C := fun x v =>
    if h0 : v.val = 0 then c₀ else if h1 : v.val = 1 then c₁ else
      colour (x ⟨v.val - 2, by have := v.isLt; simp [w, network] at this; omega⟩)
  refine Finset.sum_nbij' (fun σ e => colour.symm (σ ⟨2 + e.val, hsh e⟩)) ext
    (fun _ _ => Finset.mem_univ _) (fun x _ => by simp [ext]) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    funext v
    by_cases hv0 : v.val = 0
    · simp only [ext, hv0, ↓reduceDIte]
      rw [← hσ.1]; congr 1; exact (Fin.ext hv0).symm
    · by_cases hv1 : v.val = 1
      · simp only [ext, hv1, ↓reduceDIte]
        rw [← hσ.2]; exact congrArg σ (Fin.ext (by simp [hv1]))
      · simp only [ext, hv0, hv1, ↓reduceDIte, Equiv.apply_symm_apply]
        congr 1; apply Fin.ext; simp; omega
  · intro x _
    funext e
    have h2 : 2 + e.val ≠ 1 := by omega
    simp [ext, h2]
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have e₀ : σ ⟨0, by show 0 < 2 + code.edgeCount; omega⟩ = c₀ := hσ.1
    have e₁ : σ ⟨1, by show 1 < 2 + code.edgeCount; omega⟩ = c₁ := hσ.2
    congr 1
    · simp only [binaryWeight, w, network, pairRootEdgesBy, List.map_append, List.map_map, List.prod_append]
      congr 1
      · congr 1
        apply List.map_congr_left
        intro part hpart
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpart
        have hlt : tgt₀ (parts (variableGraph code))[j] < code.edgeCount := target_lt h₀ ⟨j, hj⟩
        simp only [Function.comp_apply, targetTie, MixedCode.binaryValue]
        rw [dite_eq_left_of_eq_true (eq_true hlt),
          dite_eq_left_of_eq_true (eq_true ⟨by show 0 < 2 + code.edgeCount; omega,
            by show 2 + _ < 2 + code.edgeCount; omega, bt₀.isLt⟩)]
        simp only [Equiv.apply_symm_apply]
        rw [← e₀]
      · congr 1
        apply List.map_congr_left
        intro part hpart
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpart
        have hlt : tgt₁ (parts (variableGraph code))[j] < code.edgeCount := target_lt h₁ ⟨j, hj⟩
        simp only [Function.comp_apply, targetTie, MixedCode.binaryValue]
        rw [dite_eq_left_of_eq_true (eq_true hlt),
          dite_eq_left_of_eq_true (eq_true ⟨by show 1 < 2 + code.edgeCount; omega,
            by show 2 + _ < 2 + code.edgeCount; omega, bt₁.isLt⟩)]
        simp only [Equiv.apply_symm_apply]
        rw [← e₁]
    · simp only [w, network, List.map_append, List.map_map, List.prod_append, map_mul, map_list_prod]
      congr 1
      · congr 1
        apply List.map_congr_left
        intro row hrow
        exact drawn_left_gateFactor₂ code well tieId _ σ row hrow
          (valid.2.2 _ (List.mem_append_left _ (List.mem_map.mpr ⟨row, hrow, rfl⟩))) hsh
      · congr 1
        apply List.map_congr_left
        intro row hrow
        exact drawn_right_gateFactor₂ code well _ σ row hrow
          (valid.2.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨row, hrow, rfl⟩))) hsh

end Pair

end SymPlGH.HolantNetwork
