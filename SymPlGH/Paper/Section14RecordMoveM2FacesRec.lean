module

public import SymPlGH.Paper.Section14RecordMoveM2FacesMoved

/-!
# The legs of the entries after the contraction (Lemma 14.8)

The entry of a dart after the contraction (`m2Entry`) is its old entry re-labelled, except at `L b`, which reads after
its own items the far side of the new crossing and the items of `rc` after its stretch, and at `ra`, which reads the
items of the stretch of `a`, the moved interval, the near side of the new crossing and the rest (`m2Entry_other`,
`m2Entry_ra`, `m2Entry_Lb`, `m2Entry_raLb`). When the normal form keeps the legs of an entry, the entry reads the old
legs, with the renamed legs `yf` and the strip legs `ys` reversed at `ra` and the old legs of the interval at `L b`
(`rec_other`, `rec_ra`, `rec_Lb`, `rec_raLb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

section Entry

variable (old : ℕ → List RItem) (Lb rc ra na nc : ℕ) (moved : List RItem) (K₀ Y : ℕ)

theorem m2Entry_other {i : ℕ} (h₁ : i ≠ Lb) (h₂ : i ≠ ra) : m2Entry old Lb rc ra na nc moved K₀ Y i = old i := by
  simp [m2Entry, h₁, h₂]

theorem m2Entry_ra (h : ra ≠ Lb) : m2Entry old Lb rc ra na nc moved K₀ Y ra =
    (old ra).take na ++ moved ++ [⟨K₀, some false, Y⟩] ++ (old ra).drop na := by
  simp [m2Entry, h]

theorem m2Entry_Lb (h : Lb ≠ ra) : m2Entry old Lb rc ra na nc moved K₀ Y Lb =
    old Lb ++ [⟨K₀, some true, Y⟩] ++ (old rc).drop nc := by
  simp [m2Entry, h]

theorem m2Entry_raLb (h : ra = Lb) (hn : na ≤ (old Lb).length) : m2Entry old Lb rc ra na nc moved K₀ Y ra =
    (old Lb).take na ++ moved ++ [⟨K₀, some false, Y⟩] ++ ((old Lb).drop na ++ [⟨K₀, some true, Y⟩] ++
      (old rc).drop nc) := by
  subst h
  simp only [m2Entry, if_true, List.append_assoc, List.take_append_of_le_length hn,
    List.drop_append_of_le_length hn]

end Entry

section Legs

variable (ws more : WordProgram) (nm : Naming) (B : ℕ) (IK oldLegs yf ys N : List ℕ) (hIK : ∀ κ ∈ IK, κ < B)

/-- Items below the bound, outside the moved interval, on the program. -/
def GoodItems (ws : WordProgram) (B : ℕ) (IK : List ℕ) (l : List RItem) : Prop :=
  ∀ it ∈ l, it.key < B ∧ it.key ∉ IK ∧ it.node < ws.length

theorem GoodItems.take {ws : WordProgram} {B : ℕ} {IK : List ℕ} {l : List RItem} (h : GoodItems ws B IK l) (n : ℕ) :
    GoodItems ws B IK (l.take n) := fun it hit => h it (List.mem_of_mem_take hit)

theorem GoodItems.drop {ws : WordProgram} {B : ℕ} {IK : List ℕ} {l : List RItem} (h : GoodItems ws B IK l) (n : ℕ) :
    GoodItems ws B IK (l.drop n) := fun it hit => h it (List.mem_of_mem_drop hit)

/-- The condition that the normal form keeps the legs of a list. -/
def FuseKeeps (ws : WordProgram) (nm₀ : Naming) (steps : List NormStep) (l : List RItem) : Prop :=
  steps = [] ∨ ∃ x, steps = [x] ∧ (∀ it ∈ l, x.written ≠ some it.key) ∧
    readingLegs ws (x.naming nm₀) (x.fuse l) = readingLegs ws (x.naming nm₀) l

include hIK

theorem rec_other (steps : List NormStep) (l : List RItem) (hg : GoodItems ws B IK l)
    (hf : FuseKeeps (ws ++ more) (m2BaseNaming nm B IK oldLegs yf ys) steps (l.map (relabel B N))) :
    readingLegs (ws ++ more) (normNaming steps (m2BaseNaming nm B IK oldLegs yf ys))
      (fuseSteps steps (l.map (relabel B N))) = readingLegs ws nm l := by
  rw [readingLegs_fuseSteps_eq _ _ steps _ hf]
  exact readingLegs_relabel ws more nm B IK oldLegs yf ys N hIK l hg

theorem rec_ra (steps : List NormStep) (l : List RItem) (na : ℕ) (moved : List RItem) (Y : ℕ)
    (hg : GoodItems ws B IK l) (hmoved : readingLegs (ws ++ more) (m2BaseNaming nm B IK oldLegs yf ys) moved = yf)
    (hY : ((ws ++ more).word Y).length = ys.length)
    (hf : FuseKeeps (ws ++ more) (m2BaseNaming nm B IK oldLegs yf ys) steps
      ((l.map (relabel B N)).take na ++ moved ++ [⟨2 * B, some false, Y⟩] ++ (l.map (relabel B N)).drop na)) :
    readingLegs (ws ++ more) (normNaming steps (m2BaseNaming nm B IK oldLegs yf ys))
      (fuseSteps steps ((l.map (relabel B N)).take na ++ moved ++ [⟨2 * B, some false, Y⟩] ++
        (l.map (relabel B N)).drop na)) =
      readingLegs ws nm (l.take na) ++ yf ++ ys.reverse ++ readingLegs ws nm (l.drop na) := by
  rw [readingLegs_fuseSteps_eq _ _ steps _ hf]
  simp only [readingLegs_app_fuse, ← List.map_take, ← List.map_drop,
    readingLegs_relabel ws more nm B IK oldLegs yf ys N hIK _ (hg.take na),
    readingLegs_relabel ws more nm B IK oldLegs yf ys N hIK _ (hg.drop na), hmoved,
    readingLegs_K₀_near _ nm B IK oldLegs yf ys Y hY]

theorem rec_Lb (steps : List NormStep) (l l' : List RItem) (nc : ℕ) (Y : ℕ)
    (hg : GoodItems ws B IK l) (hg' : GoodItems ws B IK (l'.drop nc))
    (hY : ((ws ++ more).word Y).length = oldLegs.length)
    (hf : FuseKeeps (ws ++ more) (m2BaseNaming nm B IK oldLegs yf ys) steps
      (l.map (relabel B N) ++ [⟨2 * B, some true, Y⟩] ++ (l'.map (relabel B N)).drop nc)) :
    readingLegs (ws ++ more) (normNaming steps (m2BaseNaming nm B IK oldLegs yf ys))
      (fuseSteps steps (l.map (relabel B N) ++ [⟨2 * B, some true, Y⟩] ++ (l'.map (relabel B N)).drop nc)) =
      readingLegs ws nm l ++ oldLegs ++ readingLegs ws nm (l'.drop nc) := by
  rw [readingLegs_fuseSteps_eq _ _ steps _ hf]
  simp only [readingLegs_app_fuse, ← List.map_drop,
    readingLegs_relabel ws more nm B IK oldLegs yf ys N hIK _ hg,
    readingLegs_relabel ws more nm B IK oldLegs yf ys N hIK _ hg', readingLegs_K₀_far _ nm B IK oldLegs yf ys Y hY]

theorem rec_raLb (steps : List NormStep) (l l' : List RItem) (na nc : ℕ) (moved : List RItem) (Y : ℕ)
    (hg : GoodItems ws B IK l) (hg' : GoodItems ws B IK (l'.drop nc))
    (hmoved : readingLegs (ws ++ more) (m2BaseNaming nm B IK oldLegs yf ys) moved = yf)
    (hY : ((ws ++ more).word Y).length = ys.length) (hY' : ((ws ++ more).word Y).length = oldLegs.length)
    (hf : FuseKeeps (ws ++ more) (m2BaseNaming nm B IK oldLegs yf ys) steps
      ((l.map (relabel B N)).take na ++ moved ++ [⟨2 * B, some false, Y⟩] ++
        ((l.map (relabel B N)).drop na ++ [⟨2 * B, some true, Y⟩] ++ (l'.map (relabel B N)).drop nc))) :
    readingLegs (ws ++ more) (normNaming steps (m2BaseNaming nm B IK oldLegs yf ys))
      (fuseSteps steps ((l.map (relabel B N)).take na ++ moved ++ [⟨2 * B, some false, Y⟩] ++
        ((l.map (relabel B N)).drop na ++ [⟨2 * B, some true, Y⟩] ++ (l'.map (relabel B N)).drop nc))) =
      readingLegs ws nm (l.take na) ++ yf ++ ys.reverse ++
        (readingLegs ws nm (l.drop na) ++ oldLegs ++ readingLegs ws nm (l'.drop nc)) := by
  rw [readingLegs_fuseSteps_eq _ _ steps _ hf]
  simp only [readingLegs_app_fuse, ← List.map_take, ← List.map_drop,
    readingLegs_relabel ws more nm B IK oldLegs yf ys N hIK _ (hg.take na),
    readingLegs_relabel ws more nm B IK oldLegs yf ys N hIK _ (hg.drop na),
    readingLegs_relabel ws more nm B IK oldLegs yf ys N hIK _ hg', hmoved,
    readingLegs_K₀_near _ nm B IK oldLegs yf ys Y hY, readingLegs_K₀_far _ nm B IK oldLegs yf ys Y hY']

end Legs

end SymPlGH.Paper.Section14Record
