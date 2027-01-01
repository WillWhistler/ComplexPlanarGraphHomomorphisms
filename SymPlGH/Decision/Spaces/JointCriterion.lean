module

public import SymPlGH.Decision.Spaces.Joint
public import SymPlGH.Decision.Spaces.JointCarries
public import SymPlGH.Decision.Spaces.Rigid

/-!
# The joint criterion for finitely many ordinary readings

Lemma 43.1, the joint calculation. For a finite family of
ordinary readings `t i` of one generator family in dimensions `n i`, the span
of the families obtained by evaluating **the same diagram** at all readings
(`jointSpan`) consists precisely of the families of maps `w i` satisfying
(1): every unitary carrying `t i` to `t j` carries `w i` to `w j`
(`JointCompatible`), for every pair including `i = j` (`mem_jointSpan_iff`).

Necessity is composition (`jointCompatible_of_mem`). Sufficiency follows the
text with the two facts of Theorem 13.32 as hypotheses
(`FixedTensorsStatement`, `UnitaryComparisonStatement`):

* at one reading, a map fixed by every unitary carrying the reading to itself
  is generated (`map_mem_of_equivariant'`, by bending to a fixed state);
* the closed diagrams form a unital algebra of scalar families
  (`closed_one_mem`, `smul_closed_mem`); indices agreeing on every closed
  diagram form classes (`SameClosed`), and the indicator of each class is a
  closed family (`exists_indicator`), the product of normalized separating
  scalars;
* indices in one class have the same dimension (the closed loop has value
  `n`) and are related by a unitary carrying one reading to the other, so a
  generated map with the right value at one index of a class has the right
  value at every index of it;
* cutting down by the indicators and summing over the classes gives the
  family.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces

open scoped Matrix Kronecker
open Word OrderedCoordinateMatrix

variable {G : Word Bool → Word Bool → Type}

section One

variable {n : ℕ} {t : Reading G n}

local notation "I[" W "]" => Index (fun _ : Bool => n) W

/-- **Necessity of the compatibility condition** for one reading: generated maps are carried by
every unitary carrying the reading to itself. -/
theorem homSpan_carries' {u : Matrix (Fin n) (Fin n) ℂ} (hu : u ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (h : Carries (pos := id) u G t t) {X Y : Word Bool} {m : Mat (fun _ => n) X Y}
    (hm : m ∈ (ordinary n G t).homSpan X Y) : act id u Y * m = m * act id u X := by
  have hu' : IsUnitaryR u := (isUnitaryR_iff u).2 hu
  have hc : CarriesR u t t := (carriesR_iff_carries u t t).2 h
  have hm' : m ∈ (reading (Std G) (stdRead n t)).homSpan X Y := hm
  rw [← actR_eq_act, ← actR_eq_act]
  refine Submodule.span_induction (p := fun m _ => actR u Y * m = m * actR u X) ?_ ?_ ?_ ?_ hm'
  · rintro _ ⟨D, rfl⟩
    exact read_carriesR hu' hc D
  · rw [Matrix.mul_zero, Matrix.zero_mul]
  · intro a b _ _ ha hb
    rw [Matrix.mul_add, Matrix.add_mul, ha, hb]
  · intro c a _ ha
    rw [Matrix.mul_smul, Matrix.smul_mul, ha]

/-- Bending a matrix by the cup and unbending by the cap recovers it. -/
theorem unbend' {IX JX IY : Type*} [Fintype IX] [Fintype JX] [Fintype IY] [DecidableEq IX]
    [DecidableEq JX] [DecidableEq IY] (σ : IX ≃ JX) (w : Matrix IY IX ℂ) :
    ofEquiv (Equiv.prodUnique IY Unit) * ((((1 : Matrix IY IY ℂ) ⊗ₖ evM σ) *
      ofEquiv (Equiv.prodAssoc IY JX IX)) * ((((w ⊗ₖ (1 : Matrix JX JX ℂ)) * coevM σ) ⊗ₖ
        (1 : Matrix IX IX ℂ)) * ofEquiv (Equiv.uniqueProd IX Unit).symm)) = w := by
  rw [ofEquiv_mul, mul_ofEquiv, mul_ofEquiv]
  ext y x
  simp [Matrix.mul_apply, Fintype.sum_prod_type, evM, coevM, Matrix.one_apply, ite_and,
    ← Equiv.symm_apply_eq, Matrix.submatrix_apply]
  simp only [Equiv.symm_apply_eq]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **Sufficiency of the carrying condition for one reading** (Lemma 43.1), from the fixed-tensor
statement: a map commuting with the action of every unitary carrying the
reading to itself is generated. Its bend by the ordinary cup is a fixed state
and the snake recovers it. -/
theorem map_mem_of_equivariant' (hF : FixedTensorsStatement) {X Y : Word Bool}
    (w : Mat (fun _ => n) X Y)
    (equivariant : ∀ u ∈ Matrix.unitaryGroup (Fin n) ℂ, Carries (pos := id) u G t t →
      act id u Y * w = w * act id u X) :
    w ∈ (ordinary n G t).homSpan X Y := by
  classical
  let R := reading (Std G) (stdRead n t)
  let σ := dualEquiv n X
  let s : Matrix (I[Y] × I[dual X]) Unit ℂ := (w ⊗ₖ (1 : Matrix I[dual X] I[dual X] ℂ)) * coevM σ
  have fixedS : ∀ u ∈ Matrix.unitaryGroup (Fin n) ℂ, Carries (pos := id) u G t t →
      (act id u Y ⊗ₖ act id u (dual X)) * s = s := by
    intro u hu hc
    have hcup : (act id u X ⊗ₖ act id u (dual X)) * coevM σ = coevM σ := by
      have h := homSpan_carries' hu hc (coev_mem (G := G) (t := t) X)
      exact h.trans (Matrix.mul_one _)
    have hw := equivariant u hu hc
    calc (act id u Y ⊗ₖ act id u (dual X)) * s
        = ((act id u Y * w) ⊗ₖ (act id u (dual X) * 1)) * coevM σ := by
          rw [Matrix.mul_kronecker_mul, Matrix.mul_assoc]
      _ = ((w * act id u X) ⊗ₖ (1 * act id u (dual X))) * coevM σ := by
          rw [hw, Matrix.mul_one, Matrix.one_mul]
      _ = (w ⊗ₖ 1) * ((act id u X ⊗ₖ act id u (dual X)) * coevM σ) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
      _ = s := by rw [hcup]
  have hs : s ∈ R.homSpan .empty (.tensor Y (dual X)) := by
    have h := hF G n t (.tensor Y (dual X)) (fun a => s a ()) (by
      intro u hu hc
      funext a
      have := congrFun (congrFun (fixedS u hu hc) a) ()
      rw [Matrix.mul_apply] at this
      exact this)
    have e : (Matrix.of fun a (_ : Unit) => s a () : Mat (fun _ => n) .empty (.tensor Y (dual X))) = s := by
      ext a u; cases u; rfl
    rw [e] at h
    exact h
  have key := unbend' σ w
  have mem : ofEquiv (Equiv.prodUnique I[Y] Unit) * ((((1 : Matrix I[Y] I[Y] ℂ) ⊗ₖ evM σ) *
      ofEquiv (Equiv.prodAssoc I[Y] I[dual X] I[X])) * (((s) ⊗ₖ (1 : Matrix I[X] I[X] ℂ)) *
        ofEquiv (Equiv.uniqueProd I[X] Unit).symm)) ∈ R.homSpan X Y := by
    refine R.comp_mem ?_ (R.unitR_mem Y)
    refine R.comp_mem (Y := .tensor (.tensor Y (dual X)) X) ?_ ?_
    · exact R.comp_mem (R.ofEquiv_mem_symm (R.unitL_mem X)) (R.tensor_mem hs (R.one_mem X))
    · exact R.comp_mem (R.assoc_mem _ _ _) (R.tensor_mem (R.one_mem Y) (ev_mem (G := G) (t := t) X))
  have : w ∈ R.homSpan X Y := by
    rw [← key]
    exact mem
  exact this

end One

section Scalars

/-- The scalar product `E • D` of a diagram by a closed diagram. -/
def smulDiagram {X Y : Word Bool} (D : Diagram (Std G) X Y) (E : Diagram (Std G) .empty .empty) :
    Diagram (Std G) X Y :=
  .comp (.adjoint (.unitR X)) (.comp (.tensor D E) (.unitR Y))

/-- Conjugating the Kronecker product with a `1 × 1` matrix by the unit identifications gives the
    scalar multiple. -/
theorem ofEquiv_kron_scalar {IX IY : Type*} [Fintype IX] [Fintype IY] [DecidableEq IX]
    [DecidableEq IY] (A : Matrix IY IX ℂ) (c : Matrix Unit Unit ℂ) :
    ofEquiv (Equiv.prodUnique IY Unit) * (A ⊗ₖ c) * (ofEquiv (Equiv.prodUnique IX Unit))ᴴ =
      c () () • A := by
  rw [ofEquiv_adj, ofEquiv_mul, mul_ofEquiv]
  ext y x
  simp [Matrix.kroneckerMap_apply, mul_comm]

/-- The reading of a diagram scaled by a closed diagram is the scalar of the closed diagram times
    the reading. -/
theorem read_smulDiagram {n : ℕ} (t : Reading G n) {X Y : Word Bool}
    (D : Diagram (Std G) X Y) (E : Diagram (Std G) .empty .empty) :
    (reading (Std G) (stdRead n t)).read' (smulDiagram D E) =
      (reading (Std G) (stdRead n t)).read' E () () • (reading (Std G) (stdRead n t)).read' D := by
  simp only [smulDiagram, Alphabet.read']
  exact ofEquiv_kron_scalar _ _

/-- The closed loop: the ordinary cup followed by the ordinary cap. -/
def loopDiagram : Diagram (Std G) .empty .empty :=
  .comp (.gen (Std.coev true)) (.gen (Std.ev false))

/-- The reading of the loop is the dimension. -/
theorem read_loop {n : ℕ} (t : Reading G n) :
    (reading (Std G) (stdRead n t)).read' (loopDiagram (G := G)) () () = (n : ℂ) := by
  simp only [loopDiagram, Alphabet.read', reading, stdRead]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp

end Scalars

section Joint

variable {ι : Type} (n : ι → ℕ) (t : ∀ i, Reading G (n i))

/-- The **joint span** (for Lemma 43.1): the span of the families of values of one
diagram at all readings. -/
def jointSpan (X Y : Word Bool) : Submodule ℂ (∀ i, Mat (fun _ => n i) X Y) :=
  Submodule.span ℂ (Set.range fun D : Diagram (Std G) X Y =>
    fun i => (reading (Std G) (stdRead (n i) (t i))).read' D)

/-- The carrying condition of Lemma 43.1: every unitary carrying one reading to another
carries the corresponding members of the family. -/
def JointCompatible {X Y : Word Bool} (w : ∀ i, Mat (fun _ => n i) X Y) : Prop :=
  ∀ i j (u : Matrix (Fin (n j)) (Fin (n i)) ℂ), IsUnitaryR u → CarriesR u (t i) (t j) →
    actR u Y * w i = w j * actR u X

variable {n t}

/-- The joint readings of every diagram lie in the joint span. -/
theorem diagram_mem_jointSpan {X Y : Word Bool} (D : Diagram (Std G) X Y) :
    (fun i => (reading (Std G) (stdRead (n i) (t i))).read' D) ∈ jointSpan n t X Y :=
  Submodule.subset_span ⟨D, rfl⟩

/-- **Necessity of the compatibility condition** for the joint span. -/
theorem jointCompatible_of_mem {X Y : Word Bool} {w : ∀ i, Mat (fun _ => n i) X Y}
    (hw : w ∈ jointSpan n t X Y) : JointCompatible n t w := by
  intro i j u hu hc
  refine Submodule.span_induction
    (p := fun w _ => actR u Y * w i = w j * actR u X) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨D, rfl⟩
    exact read_carriesR hu hc D
  · simp
  · intro a b _ _ ha hb
    simp only [Pi.add_apply]
    rw [Matrix.mul_add, Matrix.add_mul, ha, hb]
  · intro c a _ ha
    simp only [Pi.smul_apply]
    rw [Matrix.mul_smul, Matrix.smul_mul, ha]

/-- Every generated map at one index is the value there of a member of the
joint span. -/
theorem exists_mem_jointSpan_apply {X Y : Word Bool} (i : ι) {m : Mat (fun _ => n i) X Y}
    (hm : m ∈ (ordinary (n i) G (t i)).homSpan X Y) :
    ∃ v ∈ jointSpan n t X Y, v i = m := by
  have hm' : m ∈ (reading (Std G) (stdRead (n i) (t i))).homSpan X Y := hm
  refine Submodule.span_induction (p := fun m _ => ∃ v ∈ jointSpan n t X Y, v i = m)
    ?_ ?_ ?_ ?_ hm'
  · rintro _ ⟨D, rfl⟩
    exact ⟨_, diagram_mem_jointSpan D, rfl⟩
  · exact ⟨0, Submodule.zero_mem _, rfl⟩
  · rintro a b _ _ ⟨v, hv, rfl⟩ ⟨v', hv', rfl⟩
    exact ⟨v + v', Submodule.add_mem _ hv hv', rfl⟩
  · rintro c a _ ⟨v, hv, rfl⟩
    exact ⟨c • v, Submodule.smul_mem _ c hv, rfl⟩

/-- The constant family `1` is closed. -/
theorem closed_one_mem : (fun _ => (1 : Matrix Unit Unit ℂ)) ∈ jointSpan n t .empty .empty :=
  diagram_mem_jointSpan (Diagram.id .empty)

/-- Multiplying a member of the joint span by a closed family stays in it. -/
theorem smul_closed_mem {X Y : Word Bool} {v : ∀ i, Mat (fun _ => n i) X Y}
    {e : ∀ i, Mat (fun _ => n i) .empty .empty}
    (hv : v ∈ jointSpan n t X Y) (he : e ∈ jointSpan n t .empty .empty) :
    (fun i => e i () () • v i) ∈ jointSpan n t X Y := by
  refine Submodule.span_induction₂
    (p := fun v e _ _ => (fun i => e i () () • v i) ∈ jointSpan n t X Y) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hv he
  · rintro _ _ ⟨D, rfl⟩ ⟨E, rfl⟩
    have : (fun i => (reading (Std G) (stdRead (n i) (t i))).read' E () () •
        (reading (Std G) (stdRead (n i) (t i))).read' D) =
        fun i => (reading (Std G) (stdRead (n i) (t i))).read' (smulDiagram D E) := by
      funext i
      rw [read_smulDiagram]
    rw [this]
    exact diagram_mem_jointSpan _
  · intro _ _
    convert Submodule.zero_mem (jointSpan n t X Y) using 1
    funext i
    simp
  · intro _ _
    convert Submodule.zero_mem (jointSpan n t X Y) using 1
    funext i
    simp
  · intro a b c _ _ _ ha hb
    have : (fun i => c i () () • (a + b) i) =
        (fun i => c i () () • a i) + (fun i => c i () () • b i) := by
      funext i; simp [smul_add]
    rw [this]; exact Submodule.add_mem _ ha hb
  · intro a b c _ _ _ ha hb
    have : (fun i => (b + c) i () () • a i) =
        (fun i => b i () () • a i) + (fun i => c i () () • a i) := by
      funext i; simp [add_smul]
    rw [this]; exact Submodule.add_mem _ ha hb
  · intro r a b _ _ ha
    have : (fun i => b i () () • (r • a) i) = r • (fun i => b i () () • a i) := by
      funext i
      rw [Pi.smul_apply, Pi.smul_apply, smul_comm]
    rw [this]; exact Submodule.smul_mem _ r ha
  · intro r a b _ _ ha
    have : (fun i => (r • b) i () () • a i) = r • (fun i => b i () () • a i) := by
      funext i
      rw [Pi.smul_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_smul]
    rw [this]; exact Submodule.smul_mem _ r ha

/-- The value of a closed diagram at index `i`. -/
def closedValue (i : ι) (D : Diagram (Std G) .empty .empty) : ℂ :=
  (reading (Std G) (stdRead (n i) (t i))).read' D () ()

variable (n t) in
/-- Two indices agree on every closed diagram. -/
def SameClosed (i j : ι) : Prop :=
  ∀ D : Diagram (Std G) .empty .empty, closedValue (n := n) (t := t) i D = closedValue (n := n) (t := t) j D

/-- Readings with the same closed values have the same dimension. -/
theorem sameClosed_dim {i j : ι} (h : SameClosed n t i j) : n i = n j := by
  have e := h loopDiagram
  simp only [closedValue, read_loop] at e
  exact_mod_cast e

open Classical in
/-- **Class indicators** (for Lemma 43.1): for each index the indicator of the
indices agreeing with it on all closed diagrams is a closed family. -/
theorem exists_indicator [Fintype ι] (i : ι) :
    ∃ e ∈ jointSpan n t .empty .empty,
      ∀ k, e k () () = if SameClosed n t k i then 1 else 0 := by
  classical
  have step : ∀ s : Finset ι, ∃ e ∈ jointSpan n t .empty .empty,
      (∀ k, SameClosed n t k i → e k () () = 1) ∧
        ∀ j ∈ s, ¬ SameClosed n t j i → e j () () = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨_, closed_one_mem, fun _ _ => rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert j s hj ih =>
      obtain ⟨e, he, h1, h0⟩ := ih
      by_cases hji : SameClosed n t j i
      · refine ⟨e, he, h1, fun j' hj' hn => ?_⟩
        rcases Finset.mem_insert.1 hj' with rfl | hs
        · exact absurd hji hn
        · exact h0 j' hs hn
      · obtain ⟨D, hD⟩ : ∃ D, closedValue (n := n) (t := t) j D ≠ closedValue (n := n) (t := t) i D :=
          not_forall.mp hji
        set a := closedValue (n := n) (t := t) j D
        set b := closedValue (n := n) (t := t) i D
        have hab : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hD)
        let f : ∀ k, Mat (fun _ => n k) .empty .empty := (b - a)⁻¹ •
          ((fun k => (reading (Std G) (stdRead (n k) (t k))).read' D) -
            a • fun _ => (1 : Matrix Unit Unit ℂ))
        have hf : f ∈ jointSpan n t .empty .empty :=
          Submodule.smul_mem _ _ (Submodule.sub_mem _ (diagram_mem_jointSpan D)
            (Submodule.smul_mem _ _ closed_one_mem))
        have fval : ∀ k, f k () () = (b - a)⁻¹ * (closedValue (n := n) (t := t) k D - a) := by
          intro k
          simp [f, closedValue]
        refine ⟨fun k => f k () () • e k, smul_closed_mem he hf, ?_, ?_⟩
        · intro k hk
          have hk' : closedValue (n := n) (t := t) k D = b := hk D
          show f k () () * e k () () = 1
          rw [fval, hk', h1 k hk, mul_one]
          exact inv_mul_cancel₀ hab
        · intro j' hj' hn
          show f j' () () * e j' () () = 0
          rcases Finset.mem_insert.1 hj' with rfl | hs
          · rw [fval]
            simp [a]
          · rw [h0 j' hs hn, mul_zero]
  obtain ⟨e, he, h1, h0⟩ := step Finset.univ
  refine ⟨e, he, fun k => ?_⟩
  split_ifs with hk
  · exact h1 k hk
  · exact h0 k (Finset.mem_univ k) hk

/-- Every reading has the same closed values as itself. -/
theorem sameClosed_refl (i : ι) : SameClosed n t i i := fun _ => rfl

/-- Having the same closed values is symmetric. -/
theorem sameClosed_symm {i j : ι} (h : SameClosed n t i j) : SameClosed n t j i :=
  fun D => (h D).symm

/-- Having the same closed values is transitive. -/
theorem sameClosed_trans {i j k : ι} (h : SameClosed n t i j) (h' : SameClosed n t j k) :
    SameClosed n t i k := fun D => (h D).trans (h' D)

/-- Two readings in one class are carried to one another by a unitary. -/
theorem exists_carriesR_of_sameClosed (hC : UnitaryComparisonStatement) :
    ∀ {m k : ℕ} (_ : m = k) (s : Reading G m) (s' : Reading G k),
      (∀ D : Diagram (Std G) .empty .empty,
        (reading (Std G) (stdRead m s)).read' D () () = (reading (Std G) (stdRead k s')).read' D () ()) →
      ∃ u : Matrix (Fin k) (Fin m) ℂ, IsUnitaryR u ∧ CarriesR u s s' := by
  intro m k h s s' hcl
  subst h
  obtain ⟨u, hu, hc⟩ := hC G m s s' (fun D => by
    ext ⟨⟩ ⟨⟩
    exact hcl D)
  exact ⟨u, (isUnitaryR_iff u).2 hu, (carriesR_iff_carries u s s').2 hc⟩

/-- **The joint criterion** (Lemma 43.1, the joint calculation): a family of maps
is in the joint span of the diagrams exactly when it satisfies the carrying condition, given the
fixed-tensor and unitary-comparison statements of Section 13. -/
theorem mem_jointSpan_iff [Fintype ι] (hC : UnitaryComparisonStatement)
    (hF : FixedTensorsStatement) {X Y : Word Bool} (w : ∀ i, Mat (fun _ => n i) X Y) :
    w ∈ jointSpan n t X Y ↔ JointCompatible n t w := by
  classical
  refine ⟨jointCompatible_of_mem, fun hw => ?_⟩
  -- a member of the joint span agreeing with `w` on the class of each index
  have cls : ∀ i, ∃ v ∈ jointSpan n t X Y, ∀ k, SameClosed n t k i → v k = w k := by
    intro i
    have gen : w i ∈ (ordinary (n i) G (t i)).homSpan X Y := by
      refine map_mem_of_equivariant' hF (w i) fun u hu hc => ?_
      have := hw i i u ((isUnitaryR_iff u).2 hu) ((carriesR_iff_carries u _ _).2 hc)
      rwa [actR_eq_act, actR_eq_act] at this
    obtain ⟨v, hv, hvi⟩ := exists_mem_jointSpan_apply i gen
    refine ⟨v, hv, fun k hk => ?_⟩
    obtain ⟨u, hu, hc⟩ := exists_carriesR_of_sameClosed hC (sameClosed_dim hk).symm (t i) (t k)
      (fun D => (hk D).symm)
    have hv' := jointCompatible_of_mem hv i k u hu hc
    have hw' := hw i k u hu hc
    have e1 : v k = actR u Y * v i * (actR u X)ᴴ := by
      rw [hv', Matrix.mul_assoc, (actR_unitary hu X).2, Matrix.mul_one]
    have e2 : w k = actR u Y * w i * (actR u X)ᴴ := by
      rw [hw', Matrix.mul_assoc, (actR_unitary hu X).2, Matrix.mul_one]
    rw [e1, e2, hvi]
  choose v hv hvw using cls
  choose e he hev using fun i => exists_indicator (n := n) (t := t) i
  let c : ι → ℂ := fun i => ((Finset.univ.filter fun j => SameClosed n t j i).card : ℂ)
  have hz : ∀ i, (fun k => e i k () () • v i k) ∈ jointSpan n t X Y :=
    fun i => smul_closed_mem (hv i) (he i)
  have hsum : w = ∑ i, (c i)⁻¹ • (fun k => e i k () () • v i k) := by
    funext k
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, hev, smul_smul]
    have hterm : ∀ i, ((c i)⁻¹ * (if SameClosed n t k i then (1 : ℂ) else 0)) • v i k =
        (if SameClosed n t k i then (c k)⁻¹ else 0) • w k := by
      intro i
      split_ifs with hk
      · have hc : c i = c k := by
          simp only [c]
          congr 2
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => sameClosed_trans h (sameClosed_symm hk),
            fun h => sameClosed_trans h hk⟩
        rw [mul_one, hc, hvw i k hk]
      · simp
    simp only [hterm]
    rw [← Finset.sum_smul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun i => SameClosed n t k i).card : ℂ) = c k := by
      simp only [c]
      congr 2
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨sameClosed_symm, sameClosed_symm⟩
    have hpos : c k ≠ 0 := by
      simp only [c, ne_eq, Nat.cast_eq_zero, Finset.card_eq_zero]
      intro h
      have : k ∈ Finset.univ.filter fun j => SameClosed n t j k :=
        Finset.mem_filter.2 ⟨Finset.mem_univ k, sameClosed_refl k⟩
      rw [h] at this
      exact Finset.notMem_empty _ this
    rw [hcard, mul_inv_cancel₀ hpos, one_smul]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hz i)

end Joint

end SymPlGH.Decision.Spaces
