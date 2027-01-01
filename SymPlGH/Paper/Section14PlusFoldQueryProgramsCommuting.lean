module

public import SymPlGH.Even.Direct.TwistZstar

/-!
# The permutations of the slots commuting with a slot operation form a group (proof of Lemma 14.36)

A permutation `p` of the global slots of a slot frame commutes with a slot operation when the four lists `(p, p, p, p)`
do (`TwistOperation.Commutes`): it moves the codes by one permutation and carries the combination of three slots of
one code to the combination of their images. These permutations contain the identity and are closed under products
(`commutes_one`, `commutes_mul`), and, when the labels of the slots are injective, under inverses (`commutes_inv`); so
they form a subgroup (`commutingPerms`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace TwistOperation

variable {d : ℕ} {σ : SlotFrame d} {operation : Fin d → Fin d → Fin d → Fin d} (hop : TwistOperation σ operation)

/-- A permutation of the slots commuting with the operation. -/
def CommutesOne (p : Equiv.Perm σ.Slot) : Prop := hop.Commutes (p, p, p, p)

theorem commutes_one : hop.CommutesOne 1 :=
  ⟨1, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ _ _ h => h⟩

theorem commutes_mul {p q : Equiv.Perm σ.Slot} (hp : hop.CommutesOne p) (hq : hop.CommutesOne q) :
    hop.CommutesOne (p * q) := by
  obtain ⟨κp, hp1, -, -, -, hpc⟩ := hp
  obtain ⟨κq, hq1, -, -, -, hqc⟩ := hq
  have hm : ∀ x, ((p * q) x).1 = (κp * κq) x.1 := fun x => by simp [hp1, hq1]
  refine ⟨κp * κq, hm, hm, hm, hm, fun x₁ x₂ x₃ x h₁ h₂ h₃ h => ?_⟩
  have h' := hqc x₁ x₂ x₃ x h₁ h₂ h₃ h
  have e₁ : (q x₁).1 = (q x).1 := by rw [hq1, hq1, h₁]
  have e₂ : (q x₂).1 = (q x).1 := by rw [hq1, hq1, h₂]
  have e₃ : (q x₃).1 = (q x).1 := by rw [hq1, hq1, h₃]
  exact hpc _ _ _ _ e₁ e₂ e₃ h'

theorem commutes_inv (hinj : Function.Injective σ.label) {p : Equiv.Perm σ.Slot} (hp : hop.CommutesOne p) :
    hop.CommutesOne p⁻¹ := by
  obtain ⟨κ, hp1, -, -, -, hpc⟩ := hp
  have hpp : ∀ y, p (p⁻¹ y) = y := fun y => by simp
  have hκ : ∀ x, (p⁻¹ x).1 = κ⁻¹ x.1 := fun x => by
    rw [eq_comm, Equiv.Perm.inv_eq_iff_eq]
    have := hp1 (p⁻¹ x)
    simp only [hpp] at this
    exact this
  refine ⟨κ⁻¹, hκ, hκ, hκ, hκ, fun x₁ x₂ x₃ x h₁ h₂ h₃ h => ?_⟩
  have e₂ : (p⁻¹ x₂).1 = (p⁻¹ x₁).1 := by rw [hκ, hκ, h₁, h₂]
  have e₃ : (p⁻¹ x₃).1 = (p⁻¹ x₁).1 := by rw [hκ, hκ, h₁, h₃]
  obtain ⟨w, hw1, hw⟩ := hop.exists_combination (p⁻¹ x₁) (p⁻¹ x₂) (p⁻¹ x₃) e₂ e₃
  have hpw := hpc (p⁻¹ x₁) (p⁻¹ x₂) (p⁻¹ x₃) w hw1.symm (by rw [hw1, e₂]) (by rw [hw1, e₃]) hw
  simp only [hpp] at hpw
  have : p w = x := hinj (by rw [hpw, h])
  rw [← this]
  simpa using hw

/-- **The permutations of the slots commuting with the operation**, a subgroup when the labels are injective. -/
def commutingPerms (hinj : Function.Injective σ.label) : Subgroup (Equiv.Perm σ.Slot) where
  carrier := {p | hop.CommutesOne p}
  one_mem' := hop.commutes_one
  mul_mem' := hop.commutes_mul
  inv_mem' := hop.commutes_inv hinj

variable {M : Type*} [Group M] {GS : Type*} (ρ : M →* Equiv.Perm GS) (e : σ.Slot → GS)

/-- **The elements acting on the fixed slots by a permutation commuting with the operation**, a subgroup when the
labels are injective. -/
def liftCommuting (hinj : Function.Injective σ.label) : Subgroup M where
  carrier := {a | ∃ aS : Equiv.Perm σ.Slot, (∀ x, ρ a (e x) = e (aS x)) ∧ hop.CommutesOne aS}
  one_mem' := ⟨1, fun x => by simp, hop.commutes_one⟩
  mul_mem' := by
    rintro a b ⟨aS, ha, hca⟩ ⟨bS, hb, hcb⟩
    exact ⟨aS * bS, fun x => by simp [map_mul, hb, ha], hop.commutes_mul hca hcb⟩
  inv_mem' := by
    rintro a ⟨aS, ha, hca⟩
    refine ⟨aS⁻¹, fun x => ?_, hop.commutes_inv hinj hca⟩
    have h := ha (aS⁻¹ x)
    have h2 : aS (aS⁻¹ x) = x := by simp
    rw [h2] at h
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, h]

theorem mem_liftCommuting (hinj : Function.Injective σ.label) {a : M} :
    a ∈ hop.liftCommuting ρ e hinj ↔ ∃ aS : Equiv.Perm σ.Slot, (∀ x, ρ a (e x) = e (aS x)) ∧ hop.CommutesOne aS :=
  Iff.rfl

end TwistOperation

end SymPlGH.Record.Direct
