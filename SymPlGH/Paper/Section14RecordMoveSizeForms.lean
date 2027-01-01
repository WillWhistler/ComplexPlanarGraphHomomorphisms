module

public import SymPlGH.Paper.Section14RecordMoveSizeGrow

/-!
# The wires of the stored forms through the steps on contents (proof of Lemma 14.23)

The displacement wires of a form are at most `Z` (`BVForm.WiresLe`), and so are those of all stored forms of a record
(`Record.FormsWiresLe`). The rotations of contents keep this when the wires of the rotations are at most `Z`
(`rotFace_formsWiresLe`, `rotItems_formsWiresLe`), and the cups keep the wires (`cupFace_formsWiresLe`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The displacement wires of a form are at most `Z`.** -/
def BVForm.WiresLe (Z : ℕ) (f : BVForm) : Prop := (∀ w ∈ f.right, w ≤ Z) ∧ ∀ w ∈ f.left, w ≤ Z

/-- **The displacement wires of the stored forms of a record are at most `Z`.** -/
def Record.FormsWiresLe (Z : ℕ) (r : Record) : Prop := ∀ g ∈ r.forms, g.WiresLe Z

theorem wiresLe_none (Z n m : ℕ) : BVForm.WiresLe Z ⟨n, none, none, m⟩ := by
  constructor <;> intro w hw <;> simp at hw

theorem find_getD_wiresLe {Z : ℕ} {fs : List BVForm} (hfs : ∀ g ∈ fs, g.WiresLe Z) (p : BVForm → Bool) (n : ℕ) :
    ((fs.find? p).getD ⟨n, none, none, 0⟩).WiresLe Z := by
  rcases h : fs.find? p with _ | g
  · exact wiresLe_none Z n 0
  · exact hfs g (List.mem_of_find?_eq_some h)

theorem formOfNode_wiresLe {Z : ℕ} {r : Record} (h : r.FormsWiresLe Z) {n : ℕ} {fm : BVForm}
    (hf : r.formOfNode n = some fm) : fm.WiresLe Z :=
  h fm (List.mem_of_find?_eq_some hf)

theorem setForm_formsWiresLe {Z : ℕ} {r : Record} (h : r.FormsWiresLe Z) (c : ℕ) {g : BVForm} (hg : g.WiresLe Z) :
    (r.setForm c g).FormsWiresLe Z := by
  intro g' hg'
  simp only [Record.setForm, List.mem_map] at hg'
  obtain ⟨h₀, hh₀, rfl⟩ := hg'
  split
  · exact hg
  · exact h h₀ hh₀

theorem formsWiresLe_of_forms {Z : ℕ} {r r' : Record} (e : r'.forms = r.forms) (h : r.FormsWiresLe Z) :
    r'.FormsWiresLe Z := by
  intro g hg; rw [e] at hg; exact h g hg

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {Z : ℕ}

theorem rotateForm_wiresLe (hW : ∀ s Q b, ops.rotWire s Q b ≤ Z) (r : Record) (f : BVForm) (p : ℕ) :
    (rotateForm ops r f p).WiresLe Z := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩ <;>
  · simp only [rotateForm, Option.mem_def, Option.map_eq_some_iff] at hw
    obtain ⟨b, -, rfl⟩ := hw
    exact hW _ _ _

theorem rotFace_formsWiresLe (hW : ∀ s Q b, ops.rotWire s Q b ≤ Z) {r : Record} (h : r.FormsWiresLe Z)
    (fi p k : ℕ) : (r.rotFace ops fi p k).FormsWiresLe Z := by
  unfold Record.rotFace
  split
  · exact h
  · refine setForm_formsWiresLe (formsWiresLe_of_forms ?_ h) _ (rotateForm_wiresLe ops hW _ _ _)
    simp [Record.setContent, Record.pushExprs_eq]

theorem rotItemFace_formsWiresLe (hW : ∀ s Q b, ops.rotWire s Q b ≤ Z) {r : Record} (h : r.FormsWiresLe Z)
    (fi : ℕ) (it : Item) : (r.rotItemFace ops fi it).FormsWiresLe Z := by
  rcases it with ⟨p, _ | _⟩ | a
  · exact rotFace_formsWiresLe ops hW (r := r.pushWord _) (formsWiresLe_of_forms rfl h) _ _ _
  · exact rotFace_formsWiresLe ops hW h _ _ _
  · exact rotFace_formsWiresLe ops hW (r := r.pushWord _) (formsWiresLe_of_forms rfl h) _ _ _

theorem rotItems_formsWiresLe (hW : ∀ s Q b, ops.rotWire s Q b ≤ Z) (fi : ℕ) :
    ∀ (its : List Item) (r : Record), r.FormsWiresLe Z → (Record.rotItems ops fi its r).FormsWiresLe Z
  | [], _, h => h
  | it :: its, _, h => rotItems_formsWiresLe hW fi its _ (rotItemFace_formsWiresLe ops hW h fi it)

theorem cupFace_formsWiresLe {r : Record} (h : r.FormsWiresLe Z) (P fi pos : ℕ) :
    (r.cupFace P fi pos).FormsWiresLe Z := by
  unfold Record.cupFace
  split
  · exact h
  · next fm hfm =>
    have hw := formOfNode_wiresLe h hfm
    refine setForm_formsWiresLe (formsWiresLe_of_forms ?_ h) _ ⟨hw.1, hw.2⟩
    simp [Record.setContent, Record.pushExprs_eq]

/-! ## Forms on bank wires -/

/-- **The displacement wires of a form are bank wires of their sides.** -/
def BVForm.Banked (bank : Bool → ℕ → Prop) (f : BVForm) : Prop := OptBank bank true f.right ∧ OptBank bank false f.left

theorem banked_none (bank : Bool → ℕ → Prop) (n m : ℕ) : BVForm.Banked bank ⟨n, none, none, m⟩ := by
  constructor <;> intro w hw <;> simp at hw

theorem rotateForm_banked (hWb : ∀ s Q b, bank s b → bank s (ops.rotWire s Q b)) (r : Record) (f : BVForm) (p : ℕ)
    (h : f.Banked bank) : (rotateForm ops r f p).Banked bank := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · simp only [rotateForm, Option.mem_def, Option.map_eq_some_iff] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    exact hWb _ _ _ (h.1 b hb)
  · simp only [rotateForm, Option.mem_def, Option.map_eq_some_iff] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    exact hWb _ _ _ (h.2 b hb)

end SymPlGH.Paper.Section14Record
