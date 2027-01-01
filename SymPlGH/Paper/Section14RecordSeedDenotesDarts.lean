module

public import SymPlGH.Paper.Section14RecordSeedEntranceValue

/-!
# The darts of the open state of the entrance (Lemma 14.21)

The darts of the seed map of an instance are enumerated as the darts of its dart code (`sdart`): the rotation and the
pairing of the seed map are those of the plane map, the shores and the colours are those of the code, and the name of
a shaded corner is the name the code lists at its dart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source
open SymPlGH.Decision.Even.Open

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (x : Input D)

attribute [local irreducible] halfDegree

theorem sdart_left_code (d : (instSeedMap x).D) :
    (sdart x ((instSeedMap x).S.left d)).val = (dartCode x).left.getD (sdart x d) 0 := by
  rw [sdart_left, rotP_apply]
  simp only [dartCode]
  rw [getD_ofFn _ _ (sdart x d).isLt]

theorem sdart_right_code (d : (instSeedMap x).D) :
    (sdart x ((instSeedMap x).S.right d)).val = (dartCode x).right.getD (sdart x d) 0 := by
  rw [sdart_right, pairP_apply]
  simp only [dartCode]
  rw [getD_ofFn _ _ (sdart x d).isLt]

theorem shore_code (d : (instSeedMap x).D) :
    (instSeedMap x).C.shore d = (dartCode x).shore.getD (sdart x d) false := by
  simp only [dartCode]
  rw [getD_ofFn _ _ (sdart x d).isLt]
  show shoreSide d.1 = _
  rw [← host_sdart x d]
  show shoreSide (publicBlockFaceHost (seedGraph x) (sdart x d)) = _
  cases publicBlockFaceHost (seedGraph x) (sdart x d) <;> rfl

theorem colour_code (d : (instSeedMap x).D) :
    (instSeedMap x).C.faceColour d = (dartCode x).shaded.getD (sdart x d) false := by
  simp only [dartCode]
  rw [getD_ofFn _ _ (sdart x d).isLt]
  rfl

theorem cname_code (d : (instSeedMap x).D) : instCn x d = (dartCode x).cornerNames.getD (sdart x d) 0 := by
  simp only [dartCode]
  rw [getD_ofFn _ _ (sdart x d).isLt]
  rfl

end Instance

end SymPlGH.Paper.Section14Record
