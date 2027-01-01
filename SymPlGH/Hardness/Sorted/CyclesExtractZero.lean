module

public import SymPlGH.Hardness.Sorted.CyclesQP
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePivotIdentity

/-!
# The extraction at cube dimension zero

See Lemma 27.12. With no cube coordinates no group is occupied,
so the statement about the one-bit signatures `phi F₁ g` holds vacuously
(`matchgate_of_dim_zero`); no access to the host is used.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open PlanarHom.Boolean (Cube)
open SymPlGH.Bridge

/-- No group is occupied at cube dimension zero. -/
theorem grp_isEmpty_zero {G : Type} (group : Fin 0 → G) : IsEmpty (Net.Grp group) :=
  ⟨fun g => by obtain ⟨i, _⟩ := g.2; exact i.elim0⟩

/-- **The extraction at cube dimension zero**, without base access. -/
theorem matchgate_of_dim_zero {G : Type} (group : Fin 0 → G) {n : ℕ} {Q : Tensor 0}
    (F₁ : (oneNet n).Factorization group (fun _ => walshFn n Q)) (g : Net.Grp group) :
    CaiFuMatchgateIdentities (phi F₁ g) :=
  ((grp_isEmpty_zero group).false g).elim

end SymPlGH.Hardness.Sorted.Cycles.Extract
