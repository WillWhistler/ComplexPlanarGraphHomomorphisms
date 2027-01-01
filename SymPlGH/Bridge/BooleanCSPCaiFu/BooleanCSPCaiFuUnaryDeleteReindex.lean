module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDeletedSameBlockGeometry
/-!
# Naturality of one-port unary contraction

Deleting a physical Boolean port commutes with any bijective
renaming of the port set. This identifies the two local contraction
tables after the shared-block port equivalence in the incompatible
branch of Cai–Fu Theorem 3.5.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- A port equivalence restricts to an equivalence after deleting
corresponding ports. -/
def caiFuWithoutPortEquiv
    {First Second : Type}
    (equiv : First ≃ Second)
    (removed : First) :
    {port : First // port ≠ removed} ≃
      {port : Second // port ≠ equiv removed} where
  toFun port := ⟨equiv port.val, by
    intro h
    exact port.property (equiv.injective h)⟩
  invFun port := ⟨equiv.symm port.val, by
    intro h
    apply port.property
    calc
      port.val = equiv (equiv.symm port.val) :=
        (equiv.apply_symm_apply port.val).symm
      _ = equiv removed := by rw [h]⟩
  left_inv port := Subtype.ext (equiv.symm_apply_apply _)
  right_inv port := Subtype.ext (equiv.apply_symm_apply _)

/-- Restricting an equivalence away from a removed port acts by the equivalence. -/
@[simp] theorem caiFuWithoutPortEquiv_val
    {First Second : Type}
    (equiv : First ≃ Second)
    (removed : First)
    (port : {port : First // port ≠ removed}) :
    (caiFuWithoutPortEquiv equiv removed port).val =
      equiv port.val := rfl

/-- The inverse of the restricted equivalence acts by the inverse equivalence. -/
@[simp] theorem caiFuWithoutPortEquiv_symm_val
    {First Second : Type}
    (equiv : First ≃ Second)
    (removed : First)
    (port : {port : Second // port ≠ equiv removed}) :
    ((caiFuWithoutPortEquiv equiv removed).symm port).val =
      equiv.symm port.val := rfl

end SymPlGH.Bridge
