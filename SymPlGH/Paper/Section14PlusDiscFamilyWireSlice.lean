module

public import SymPlGH.Paper.Section14PlusDiscFamilyWireSim
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeBands

/-!
# A block of letters carried by a crossing (Lemma 14.47)

The offsets refer to the source and target of the local term. Each
chain is checked in the whole disc.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d))

set_option quotPrecheck false
set_option hygiene false
local notation "𝐰" => WireMove T code act inProgram outP X ws passes ρ c y
local notation "𝐛" => WireBands T code act inProgram outP X ws passes ρ c y

def WireSlice (f : CExpr R₀.signature) (o p q n : ℕ) : Prop :=
  ∀ j < n, ∃ a b,
    ((runSrc ws f o).map Prod.fst)[p+j]? = some a ∧
    ((runTgt ws f o).map Prod.fst)[q+j]? = some b ∧
    𝐰 a b 1

variable {T code act inProgram outP X ws passes ρ c y}
  {f g : CExpr R₀.signature} {l : H} {o p q r n vb : ℕ}
local notation "𝐒" => WireSlice T code act inProgram outP X ws passes ρ c y

theorem WireSlice.of_ends (he : runSrc ws f o = runTgt ws f o)
    (hn : n ≤ (runTgt ws f o).length) : 𝐒 f o 0 0 n := by
  intro j hj
  have hu := List.getElem?_eq_getElem (show 0 + j < ((runTgt ws f o).map Prod.fst).length by
    rw [List.length_map]; omega)
  rw [he]
  exact ⟨_, _, hu, hu, WireMove.refl _⟩

theorem WireSlice.tensor_left (h : 𝐒 f o p q n) (g : CExpr R₀.signature) :
    𝐒 (.tensor f g) o p q n := by
  intro j hj
  obtain ⟨a,b,ha,hb,hw⟩ := h j hj
  refine ⟨a,b,?_,?_,hw⟩
  · rw [runSrc, List.map_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1, ha]
  · rw [runTgt, List.map_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1, hb]

theorem WireSlice.tensor_right (h : 𝐒 g (o + leafCount f) p q n)
    {p' q' : ℕ} (hp : (runSrc ws f o).length + p = p') (hq : (runTgt ws f o).length + q = q') :
    𝐒 (.tensor f g) o p' q' n := by
  intro j hj
  obtain ⟨a,b,ha,hb,hw⟩ := h j hj
  refine ⟨a,b,?_,?_,hw⟩
  · rw [runSrc, List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
      List.length_map, show p' + j - (runSrc ws f o).length = p + j by omega, ha]
  · rw [runTgt, List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
      List.length_map, show q' + j - (runTgt ws f o).length = q + j by omega, hb]

theorem WireSlice.comp (hf : 𝐒 f o p r n) (hg : 𝐒 g (o + leafCount f) r q n)
    (h : 𝐛 l (.comp f g) o vb) (hact : ∀ t, act t 1 = 1) (hfree : OccFree g = true) :
    𝐒 (.comp f g) o p q n := by
  intro j hj
  obtain ⟨a,b,ha,hb,hw⟩ := hf j hj
  obtain ⟨u,v,hu,hv,hz⟩ := hg j hj
  exact ⟨a,v,by rw [runSrc]; exact ha,by rw [runTgt]; exact hv,
    (hw.trans_one_left (h.free hact hfree hb hu)).trans_one_right hz⟩

end SymPlGH.Paper.Section14Record
