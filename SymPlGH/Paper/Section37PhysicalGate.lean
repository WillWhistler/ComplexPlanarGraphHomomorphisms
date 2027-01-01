module

public import SymPlGH.Problem.CablePairRooted

/-!
# Lemma 37.3(a) on physical colours: the stemmed gate and the pinned pair value

§37.3, the cables of the network read on physical colours. The left gates of a
drawn palette are stemmed: each port is joined to the new port by one edge of a
label `T`. On physical colours `T` is not the identity; it is a stochastic
matrix (`∑ y, T x y = 1`) supported on the fibres of a map `π`
(`T x y ≠ 0 → π x = π y`), for instance `t⁻¹ J` with `J` the indicator of equal
classes and `t` the class size. When the boundary value of the drawing is
constant on the fibres of `π` in every argument, the stemmed template has the
same signature (`templateSignature_stemmed_fibre`).

The value of the gate network with two pinned roots (`pairValue_targets_fibre`)
and of the compiled cable with two pinned roots (`pairCableValue_fibre`) then
hold with the gate equality in place of an identity stem.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.PhysicalCable

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork SymPlGH.OrderedGateFamily SymPlGH.Statement PlanarHom.Fisher
open SymPlGH.IsingAmbient PlanarHom.GraphComponentCode SymPlGH.HolantNetwork SymPlGH.Cable
open SymPlGH SymPlGH.MixedRootedClass
open scoped Classical BigOperators

/-- **The stemmed gate on fibres**: a stem label that is stochastic and
supported on the fibres of `π` leaves the signature of a drawing whose
boundary value is constant on these fibres unchanged. -/
theorem templateSignature_stemmed_fibre {C K I : Type} [Fintype C] [CommSemiring K] {b n : ℕ}
    {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (D : OrderedBoundaryDrawing G) (label : E → Fin b) (stem : Fin b)
    (M : Fin b → Matrix C C K) (π : C → I) (row : ∀ x, ∑ y, M stem x y = 1)
    (supp : ∀ x y, M stem x y ≠ 0 → π x = π y)
    (inv : ∀ mid mid' : Fin n → C, (∀ i, π (mid i) = π (mid' i)) →
      SymPlGH.boundaryGraphValue G (fun e => M (label e)) (fun _ => 1) mid =
        SymPlGH.boundaryGraphValue G (fun e => M (label e)) (fun _ => 1) mid')
    (pins : Fin n → C) :
    templateSignature (DrawnTemplate.stemmed G D label stem).template M Fin.elim0 pins =
      SymPlGH.boundaryGraphValue G (fun e => M (label e)) (fun _ => 1) pins := by
  rw [DrawnTemplate.stemmed, DrawnTemplate.templateSignature_ofDrawing]
  have h : (fun e : E ⊕ Fin n => M (Sum.elim label (fun _ => stem) e)) =
      Sum.elim (fun e => M (label e)) (fun _ : Fin n => M stem) := by
    funext x; rcases x <;> rfl
  rw [h, boundaryGraphValue_portStems]
  have step : ∀ mid : Fin n → C,
      SymPlGH.boundaryGraphValue G (fun e => M (label e)) (fun _ => 1) mid * ∏ i, M stem (pins i) (mid i) =
        SymPlGH.boundaryGraphValue G (fun e => M (label e)) (fun _ => 1) pins *
          ∏ i, M stem (pins i) (mid i) := by
    intro mid
    by_cases hz : ∏ i, M stem (pins i) (mid i) = 0
    · rw [hz, mul_zero, mul_zero]
    · rw [inv mid pins fun i => (supp _ _ fun h0 => hz (Finset.prod_eq_zero (Finset.mem_univ i) h0)).symm]
  rw [Finset.sum_congr rfl fun mid _ => step mid, ← Finset.mul_sum]
  have hsum : ∑ mid : Fin n → C, ∏ i, M stem (pins i) (mid i) = 1 := by
    rw [← Fintype.prod_sum (fun i y => M stem (pins i) y)]
    simp [row]
  rw [hsum, mul_one]

section Pair

variable {A K C : Type} [CommSemiring A] [Field K] [Fintype C] {d b : ℕ}
variable {ι : A →+* K} {M : Fin b → Matrix C C K} {colour : Fin d ≃ C} {pal : Palette A d}
variable {drawLeft : ∀ i : Fin pal.left.length, BinaryDrawing ι M colour (pal.left.get i)}
variable {drawRight : ∀ i : Fin pal.right.length, BinaryDrawing ι M colour (pal.right.get i)}
variable {tie : Fin b} (bt₀ bt₁ : Fin b)

/-- The left templates have the signatures of their drawings. -/
def GateLeft (pal : Palette A d) (drawLeft : ∀ i : Fin pal.left.length, BinaryDrawing ι M colour (pal.left.get i))
    (tie : Fin b) : Prop :=
  ∀ (i : Fin pal.left.length) (pins : Fin (pal.left.get i).arity → C),
    templateSignature (leftTemplate pal drawLeft tie i).template M Fin.elim0 pins =
      SymPlGH.boundaryGraphValue (drawLeft i).graph (fun ε => M ((drawLeft i).kind ε)) (fun _ => 1) pins

/-- A stochastic stem on fibres gives the gate equality when every left
signature is constant on the fibres of `π ∘ colour` in each argument. -/
theorem gateLeft_of_fibre {I : Type} (π : C → I) (row : ∀ x, ∑ y, M tie x y = 1)
    (supp : ∀ x y, M tie x y ≠ 0 → π x = π y)
    (invL : ∀ (i : Fin pal.left.length) (x x' : Fin (pal.left.get i).arity → Fin d),
      (∀ j, π (colour (x j)) = π (colour (x' j))) → (pal.left.get i).table x = (pal.left.get i).table x') :
    GateLeft pal drawLeft tie := by
  intro i pins
  refine templateSignature_stemmed_fibre _ _ _ _ M π row supp ?_ pins
  intro mid mid' hmid
  have hv : ∀ m : Fin (pal.left.get i).arity → C,
      SymPlGH.boundaryGraphValue (drawLeft i).graph (fun ε => M ((drawLeft i).kind ε)) (fun _ => 1) m =
        ι ((pal.left.get i).table (colour.symm ∘ m)) := by
    intro m
    rw [(drawLeft i).value]
    congr 1
    funext j
    simp
  rw [hv, hv, invL i (colour.symm ∘ mid) (colour.symm ∘ mid') (fun j => by simpa using hmid j)]

theorem drawn_left_gateFactor₂_fibre (code : RawCode) (well : code.WellFormed pal)
    (gate : GateLeft pal drawLeft tie)
    (shared : ℕ) (σ : Fin shared → C) (row : Row code.edgeCount) (hrow : row ∈ code.left)
    (hv : (rowGate 0 2 row).Valid (templates (drawnFamily pal drawLeft drawRight tie)) shared)
    (hsh : ∀ x : Fin code.edgeCount, 2 + x.val < shared) :
    gateFactor (templates (drawnFamily pal drawLeft drawRight tie)) M Fin.elim0 shared σ (rowGate 0 2 row) =
      ι (rowValue pal.left (fun x => colour.symm (σ ⟨2 + x.val, hsh x⟩)) row) := by
  obtain ⟨hlab, hlen⟩ := well.1 row hrow
  let i : Fin pal.left.length := ⟨row.label, hlab⟩
  rw [gateFactor_rowGate _ shared σ 0 2 row _ _ (drawn_ht_left code row hlab) hv hlen]
  refine (gate i _).trans ?_
  refine Eq.trans ?_ (congrArg ι (rowValue_eq pal.left _ row hlab hlen)).symm
  refine Eq.trans ?_ ((drawLeft i).value _).symm
  congr 1
  funext j
  change _ = colour (colour.symm _)
  rw [Equiv.apply_symm_apply]

/-- **The value of the drawn gate network with two roots tied to chosen
variables**, the roots pinned at `c₀` and `c₁`, from the gate equality of the
left templates. -/
theorem pairValue_targets_fibre (code : RawCode) (well : code.WellFormed pal) (gate : GateLeft pal drawLeft tie)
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
        exact drawn_left_gateFactor₂_fibre code well gate _ σ row hrow
          (valid.2.2 _ (List.mem_append_left _ (List.mem_map.mpr ⟨row, hrow, rfl⟩))) hsh
      · congr 1
        apply List.map_congr_left
        intro row hrow
        exact drawn_right_gateFactor₂ code well _ σ row hrow
          (valid.2.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨row, hrow, rfl⟩))) hsh

end Pair

section Assembly

variable {d b w : ℕ} (pal : Presentation d) {F : PlanarCounting.Statement.ExactFieldPresentation}
variable {C Bk₀ Bk₁ I : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ (Fin w → C)}
variable {ι : pal.K →+* F.K}
variable (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing w ι M colour false (pal.palette.left.get i))
variable (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing w ι M colour true (pal.palette.right.get i))
variable (tie bt₀ bt₁ : Fin b) (s₀ s₁ : Fin w)

/-- The left signatures on the strands are constant on fibres when the left
signatures are constant on the fibres of `π` strandwise. -/
theorem cable_gateLeft (π : C → I) (row : ∀ x, ∑ y, M tie x y = 1)
    (supp : ∀ x y, M tie x y ≠ 0 → π x = π y)
    (invL : ∀ (i : Fin pal.palette.left.length) (x x' : Fin (pal.palette.left.get i).arity → Fin d),
      (∀ p s, π (colour (x p) s) = π (colour (x' p) s)) →
        (pal.palette.left.get i).table x = (pal.palette.left.get i).table x') :
    GateLeft (cablePresentation pal w C colour).palette (cableLeft pal drawLeft) tie := by
  refine gateLeft_of_fibre π row supp ?_
  intro i y y' hy
  have key : ∀ (τ : SymPlGH.Statement.Signature pal.K (Fintype.card C))
      (_ : cableSig w colour false (pal.palette.left.get (Fin.cast (by simp [cablePresentation, cablePalette]) i)) = τ)
      (y y' : Fin τ.arity → Fin (Fintype.card C)),
      (∀ q, π (colourIndex C (y q)) = π (colourIndex C (y' q))) → τ.table y = τ.table y' := by
    rintro τ rfl y y' hy
    show (pal.palette.left.get _).table _ = (pal.palette.left.get _).table _
    apply invL
    intro p s
    simp only [Equiv.apply_symm_apply]
    exact hy _
  exact key _ (cable_left_get pal i) y y' hy

variable (blockOf₀ : C → Bk₀) (blockOf₁ : C → Bk₁)
  (hbt₀ : ∀ x y, M bt₀ x y = if blockOf₀ x = blockOf₀ y then 1 else 0)
  (hbt₁ : ∀ x y, M bt₁ x y = if blockOf₁ x = blockOf₁ y then 1 else 0)
  (blockLocal₀ : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin d,
    (∃ p p', blockOf₀ (colour (x p) s₀) ≠ blockOf₀ (colour (x p') s₀)) → σ.table x = 0)
  (blockLocal₁ : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin d,
    (∃ p p', blockOf₁ (colour (x p) s₁) ≠ blockOf₁ (colour (x p') s₁)) → σ.table x = 0)

include hbt₀ hbt₁ blockLocal₀ blockLocal₁ in
/-- **The value with two pinned roots** from the gate equality of the left
templates: the Holant value of the palette restricted to the block of `c₁` on
the strand `s₁` and to the block of `c₀` on the strand `s₀`. -/
theorem pairCableValue_fibre (hw : 0 < w) (code : RawCode) (well : code.WellFormed pal.palette)
    (gate : GateLeft (cablePresentation pal w C colour).palette (cableLeft pal drawLeft) tie)
    (c₀ c₁ : C) :
    MixedRootedPair.rootedPairValue M id id (c₀, c₁)
        ((0, 1), pairCableGraph pal drawLeft drawRight tie bt₀ bt₁ s₀ s₁ code) =
      ι (holant (restrictBlockBy (restrictBlockBy pal.palette (fun x => blockOf₁ (colour x s₁) = blockOf₁ c₁))
        (fun x => blockOf₀ (colour x s₀) = blockOf₀ c₀)) code) := by
  have cwell := cable_wellFormed colour pal.palette code well
  have htgt₀ := cableTarget_in code well.2.2.1 s₀
  have htgt₁ := cableTarget_in code well.2.2.1 s₁
  refine (pairValue_targets_fibre (pal := (cablePresentation pal w C colour).palette)
    (drawLeft := cableLeft pal drawLeft) (drawRight := cableRight pal drawRight) bt₀ bt₁ (cableCode w code)
    cwell gate htgt₀ htgt₁ c₀ c₁).trans ?_
  unfold holant
  rw [map_sum]
  let blk₀ : Fin d → Bk₀ := fun x => blockOf₀ (colour x s₀)
  let blk₁ : Fin d → Bk₁ := fun x => blockOf₁ (colour x s₁)
  have targets : ∀ s : Fin w, TargetIn (cableCode w code) (cableTarget w s) →
      (∀ e ∈ (parts (variableGraph (cableCode w code))).map (fun P => cableTarget w s P / w), e < code.edgeCount) ∧
      ∀ x : Fin code.edgeCount, ∃ e ∈ (parts (variableGraph (cableCode w code))).map
        (fun P => cableTarget w s P / w), Reach (variableGraph code).edges e x.val := by
    intro s htgt
    refine ⟨fun e he => ?_, fun x => ?_⟩
    · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp he
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
      have := target_lt htgt ⟨j, hj⟩
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
    · obtain ⟨P, hP, hq⟩ := vertex_mem_part (variableGraph (cableCode w code)) (cableEdge x s).val
        (cableEdge x s).isLt
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
      refine ⟨_, List.mem_map.mpr ⟨_, hP, rfl⟩, ?_⟩
      have reach := together_reach (variableGraph (cableCode w code)) ⟨_, hP, htgt ⟨j, hj⟩, hq⟩
      have := cable_reach_project code reach
      rwa [cableEdge_val_div] at this
  obtain ⟨hes₀, cover₀⟩ := targets s₀ htgt₀
  obtain ⟨hes₁, cover₁⟩ := targets s₁ htgt₁
  refine Fintype.sum_equiv (strandAssignmentEquiv w code.edgeCount colour) _ _ (fun a' => ?_)
  let a := strandAssignmentEquiv w code.edgeCount colour a'
  have hcol : ∀ (x : Fin code.edgeCount) (t : Fin w), colour (a x) t = colourIndex C (a' (cableEdge x t)) := by
    intro x t
    simp [a, strandAssignmentEquiv]
  have hrows : ((cableCode w code).left.map (rowValue (cablePresentation pal w C colour).palette.left a')).prod *
      ((cableCode w code).right.map (rowValue (cablePresentation pal w C colour).palette.right a')).prod =
      (code.left.map (rowValue pal.palette.left a)).prod * (code.right.map (rowValue pal.palette.right a)).prod := by
    simp only [cableCode, List.map_map]
    congr 2
    · apply List.map_congr_left; intro row _; exact rowValue_cable hw colour false pal.palette.left a' row
    · apply List.map_congr_left; intro row _; exact rowValue_cable hw colour true pal.palette.right a' row
  have hties : ∀ {B : Type} (s : Fin w) (blockOf : C → B) (bt : Fin b) (c : C),
      (∀ x y, M bt x y = if blockOf x = blockOf y then 1 else 0) →
      TargetIn (cableCode w code) (cableTarget w s) →
      ((parts (variableGraph (cableCode w code))).map
        (targetTie M bt (colourIndex C) c (cableTarget w s) a')).prod =
        (((parts (variableGraph (cableCode w code))).map fun P => cableTarget w s P / w).map
          (edgeTie (fun x => blockOf (colour x s)) (blockOf c) a)).prod := by
    intro B s blockOf bt c hbt htgt
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    intro P hP
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
    have hlt : cableTarget w s (parts (variableGraph (cableCode w code)))[j] < code.edgeCount * w :=
      target_lt htgt ⟨j, hj⟩
    have hlt' : cableTarget w s (parts (variableGraph (cableCode w code)))[j] / w < code.edgeCount :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
    simp only [Function.comp_apply, targetTie, edgeTie]
    rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt'), hbt]
    simp only [hcol]
    rw [cableEdge_target s _ hlt hlt', eq_comm (a := blockOf c)]
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (hties s₀ blockOf₀ bt₀ c₀ hbt₀ htgt₀)
    (hties s₁ blockOf₁ bt₁ c₁ hbt₁ htgt₁)) (congrArg ι hrows)).trans ?_
  rw [mul_assoc, ties_block ι pal.palette blk₁ (blockOf₁ c₁) code well blockLocal₁ _ hes₁ cover₁ a]
  exact ties_block ι (restrictBlockBy pal.palette (fun x => blk₁ x = blockOf₁ c₁)) blk₀ (blockOf₀ c₀) code
    (wellFormed_restrictBlockBy _ pal.palette code well)
    (blockLocal_restrictBlockBy _ pal.palette blk₀ blockLocal₀) _ hes₀ cover₀ a

end Assembly

end SymPlGH.Paper.PhysicalCable
