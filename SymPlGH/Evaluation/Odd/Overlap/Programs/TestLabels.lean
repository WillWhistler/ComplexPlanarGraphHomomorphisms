module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.TestInstances
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ResolvedRecords

/-!
# Labels and records of the test overlaps

Theorem 15.22 (the complete-tuple tests of the witness: if two end corners differ
they are disjoint for this site resolution, so the pairing vanishes. Otherwise both are replaced by the
smaller corner) and Lemmas 12.7 and 12.8 (cap rule).

The labels of a test word are those of the position each of its sites copies (`normLabels`); in
the kernel word the copies `1, 2` carry the labels `z`, the copies `3, 4` the labels `z′`, and the
four copies of the site `j` the label `z_j` (`kernLabels`), which is the right corner when the
points of `z_j` and `z′_j` at the type of the site `j` agree (`PointAgree`). The test records are
the records of a resolution step for the twisted list (`normRecord`, `kernRecord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Tests

open Twist Resolved
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}

/-- The labels of the word `A A B B`: each site carries the label of the position it copies. -/
def normLabels {n : ℕ} (j : ℕ) (z : Fin n → Fin (labelCount m)) (N : ℕ) (q : Fin N) : Fin (labelCount m) :=
  if h : origN j n q < n then z ⟨origN j n q, h⟩ else ⟨0, labelCount_pos m⟩

/-- The labels of the word `A⁴ J⁴ C⁴`: copies `1, 2` from `z`, copies `3, 4` from `z′`, the four
copies of the site `j` from `z`. -/
def kernLabels {n : ℕ} (j : ℕ) (z z' : Fin n → Fin (labelCount m)) (N : ℕ) (q : Fin N) :
    Fin (labelCount m) :=
  if h : (origK j n q).1 < n then
    (if (origK j n q).1 = j ∨ (origK j n q).2 < 2 then z ⟨(origK j n q).1, h⟩ else z' ⟨(origK j n q).1, h⟩)
  else ⟨0, labelCount_pos m⟩

/-- The points of the two labels at the type of the site `j` agree. -/
def PointAgree {n : ℕ} (w : List (Fin S.types)) (j : Fin n) (hw : w.length = n)
    (z z' : Fin n → Fin (labelCount m)) : Prop :=
  ∀ ht : 0 < m (w[j.val]'(hw ▸ j.isLt)), pointOf m (z j) _ ht = pointOf m (z' j) _ ht

/-- **The norm test record** `Σ |u_j(z)|²`, for a valid test input. -/
def normRecord (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
    (x : OverlapInstance (spinors.map K.ι)) (j : ℕ)
    (valid : OverlapValid ((twistSpinors spinors).map K.ι) (normRaw spinors x.val j))
    (z : Fin x.val.1.length → Fin (labelCount m)) : K.E.K :=
  record K (twistSpinors spinors) c0 ⟨normRaw spinors x.val j, valid⟩
    (normLabels j z (normRaw spinors x.val j).1.length)

/-- **The kernel test record** `Tr(M_z M_{z′})`, for a valid test input and agreeing points. -/
def kernRecord (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
    (x : OverlapInstance (spinors.map K.ι)) (j : ℕ)
    (valid : OverlapValid ((twistSpinors spinors).map K.ι) (kernRaw spinors x.val x.val j))
    (z z' : Fin x.val.1.length → Fin (labelCount m)) : K.E.K :=
  record K (twistSpinors spinors) c0 ⟨kernRaw spinors x.val x.val j, valid⟩
    (kernLabels j z z' (kernRaw spinors x.val x.val j).1.length)

end Tests

end SymPlGH.Evaluation.Odd.Overlap
