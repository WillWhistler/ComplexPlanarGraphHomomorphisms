module

public import SymPlGH.Paper.Section14RecordMoveWBDarts
public import SymPlGH.Paper.Section14RecordDartCodeLinv

/-!
# The dart code after the unshaded bigon, with the corner names of the merge (Theorem 14.10)

After the unshaded bigon at the dart `d` the surviving darts are those of `ubCode`; the merge of the two shaded faces
gives the surviving black corner of the left vertex (at `L⁻¹ L⁻¹ d`) the name of the corner at `d` and that of the
right vertex (at `L⁻¹ (R d)`) the name of the corner at `F d` (`OState.mgCname`). `wbCode` is `ubCode` with these two
names; it has the count, the rotation, the pairing, the shores and the colours of `ubCode`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

/-- **The dart code after the unshaded bigon at `d`, with the names of the merged corners**: the corner at
`L⁻¹ (R d)` takes the name of the corner at `F d`, then the corner at `L⁻¹ L⁻¹ d` takes the name of the corner at
`d`. -/
def wbCode (c : DartCode) (d : ℕ) : DartCode :=
  { ubCode c d with
    cornerNames := (((ubCode c d).cornerNames.set (rankBelow (ubKeep c d) (c.Linv (c.R d)))
        (c.cornerNames.getD (c.F d) 0)).set (rankBelow (ubKeep c d) (c.Linv (c.Linv d))) (c.cornerNames.getD d 0)) }

theorem wbCode_count (c : DartCode) (d : ℕ) : (wbCode c d).count = (ubCode c d).count := rfl

theorem wbCode_left (c : DartCode) (d : ℕ) : (wbCode c d).left = (ubCode c d).left := rfl

theorem wbCode_right (c : DartCode) (d : ℕ) : (wbCode c d).right = (ubCode c d).right := rfl

theorem wbCode_shore (c : DartCode) (d : ℕ) : (wbCode c d).shore = (ubCode c d).shore := rfl

theorem wbCode_shaded (c : DartCode) (d : ℕ) : (wbCode c d).shaded = (ubCode c d).shaded := rfl

theorem wbCode_cornerNames (c : DartCode) (d : ℕ) : (wbCode c d).cornerNames =
    (((ubCode c d).cornerNames.set (rankBelow (ubKeep c d) (c.Linv (c.R d)))
        (c.cornerNames.getD (c.F d) 0)).set (rankBelow (ubKeep c d) (c.Linv (c.Linv d))) (c.cornerNames.getD d 0)) :=
  rfl

end SymPlGH.Paper.Section14Record
