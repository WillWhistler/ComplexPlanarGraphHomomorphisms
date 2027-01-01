module

public import SymPlGH.Even.Direct.TurnValues

/-!
# The value of a turn slot over a base of leaves (Section 14.10, Lemma 14.47; Lemma 14.37)

Over the base of group words that reads the unit at the address `0` and the leaf `j` at every address `1 ≤ j ≤ N`
(`leafBase N`), the value of a reference slot (`turnValue`) is the list of the product of the value of its member and
of the values of its decorations, outermost first (`turnValue_inl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The base of leaves**: the unit at the address `0`, the leaf `j` at the address `j` for `1 ≤ j ≤ N`. -/
def leafBase (N : ℕ) : List GroupWordNode := .one :: (List.range N).map fun j => .leaf (j + 1)

theorem leafBase_zero (N : ℕ) : (leafBase N)[0]? = some .one := rfl

theorem groupWordValuesFrom_leaves {G : Type} [Group G] (f : ℕ → G) :
    ∀ (js : List ℕ) (acc : List G), groupWordValuesFrom f acc (js.map GroupWordNode.leaf) = acc ++ js.map f
  | [], acc => by simp [groupWordValuesFrom]
  | j :: js, acc => by
      simp only [List.map_cons, groupWordValuesFrom, GroupWordNode.read]
      rw [groupWordValuesFrom_leaves f js]
      simp

/-- **The base of leaves reads the leaves**, the unit at `0`. -/
theorem groupWordValue_leafBase {G : Type} [Group G] (f : ℕ → G) (hf : f 0 = 1) (N : ℕ) {a : ℕ} (ha : a ≤ N) :
    groupWordValue (leafBase N) f a = f a := by
  have hv : groupWordValuesFrom f [] (leafBase N) = (List.range (N + 1)).map f := by
    show groupWordValuesFrom f ([] ++ [GroupWordNode.read f [] .one]) ((List.range N).map fun j => .leaf (j + 1)) = _
    have hm : ((List.range N).map fun j => GroupWordNode.leaf (j + 1)) =
        ((List.range N).map (· + 1)).map GroupWordNode.leaf := by simp [Function.comp_def]
    rw [hm, groupWordValuesFrom_leaves f]
    simp only [List.nil_append, GroupWordNode.read, List.map_map, List.range_succ_eq_map, List.map_cons, hf,
      List.singleton_append]
  unfold groupWordValue
  rw [hv, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {act : H → RT.Perms → RT.Perms}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)

/-- **The value of a reference slot over the base of leaves**: the list of the product of the value of its member and
of the values of its decorations, outermost first, when the leaf at `0` is the unit and the member and the
decorations are leaves of the base. -/
theorem turnValue_inl (N : ℕ) (leaf : ℕ → RT.Perms × H) (hleaf : leaf 0 = (1, 1)) (P : DecoProgram)
    (data : List (SlotDatum RT)) {m a : ℕ} {t : DecoLetter} (hm : data[m]? = some (.inl (a, t))) (ha : a ≤ N)
    (hh : ∀ h ∈ t.2.2, decoOfAddr H P h ≤ N) :
    turnValue H τ (leafBase N) P data leaf m =
      listHom hact hmul ((⟨(leaf a).1, (leaf a).2⟩ : RT.Perms ⋊[actHom hact hmul] H) *
        ((t.2.2.map (decoOfAddr H P)).map fun j => (⟨(leaf j).1, (leaf j).2⟩ : RT.Perms ⋊[actHom hact hmul] H)).prod) := by
  set pv : ℕ → RT.Perms ⋊[actHom hact hmul] H := fun j => ⟨(leaf j).1, (leaf j).2⟩ with hpv
  have hpv0 : pv 0 = 1 := by
    simp only [hpv, hleaf]
    rfl
  have hes : (turnEntries H (leafBase N) P data)[m]? = some (guardAddr (leafBase N) a,
      (t.2.2.map (decoOfAddr H P)).map (guardAddr (leafBase N))) := by
    unfold turnEntries
    rw [List.getElem?_map, hm]
    rfl
  obtain ⟨-, -, hval⟩ := productWords_spec pv (turnEntries H (leafBase N) P data) (leafBase N) (fun e he => by
    unfold turnEntries at he
    obtain ⟨sd, -, rfl⟩ := List.mem_map.mp he
    cases sd with
    | inl dl =>
        refine ⟨guardAddr_lt (leafBase_zero N) _, fun h hh' => ?_⟩
        obtain ⟨h', -, rfl⟩ := List.mem_map.mp hh'
        exact guardAddr_lt (leafBase_zero N) _
    | inr _ => exact ⟨by simp [leafBase], fun h hh' => by simp at hh'⟩)
  obtain ⟨w, hw, hv⟩ := hval m _ hes
  unfold turnValue
  rw [List.getD_eq_getElem?_getD, hw, Option.getD_some, pairValue_list hact hmul, ← listHom_apply hact hmul]
  congr 1
  show groupWordValue _ pv w = _
  rw [hv, groupWordValue_guardAddr (leafBase_zero N), groupWordValue_leafBase pv hpv0 N ha, List.map_map]
  congr 1
  congr 1
  apply List.map_congr_left
  intro h hh'
  obtain ⟨h', hh'', rfl⟩ := List.mem_map.mp hh'
  simp only [Function.comp_apply]
  rw [groupWordValue_guardAddr (leafBase_zero N), groupWordValue_leafBase pv hpv0 N (hh h' hh'')]

end SymPlGH.Paper.Section14Record
