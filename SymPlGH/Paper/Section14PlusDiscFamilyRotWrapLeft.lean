module

public import SymPlGH.Paper.Section14PlusDiscFamilyWireSlice
public import SymPlGH.Paper.Section14PlusDiscFamilyBandCup
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupTree

/-!
# The left letter of the cup of a rotation wrap (Lemma 14.47)

The left letter of the cup of a rotation wrap passes the crossing and enters the identity beside the child, with the
arm move of the child (`WireBands.rotWrapLeft`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws W : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {ρ : H} {c : CExpr P.R.signature} {y : List (Fin d)}
  {l : H} {o vb p j : ℕ} {ps : List (ℕ × Bool)}
  {i₀ i₁ i₂ b χ : CExpr P.R.signature}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐰" => WireMove T code act inProgram outP X W passes ρ c y
local notation "𝐛" => WireBands T code act inProgram outP X W passes ρ c y
local notation "𝐒" => WireSlice T code act inProgram outP X W passes ρ c y
local notation "𝐂" => CExpr.tensor i₀ (Cat.cupPorts ws ps)
local notation "𝐈" => CExpr.tensor χ i₂
local notation "𝐭" => CExpr.tensor i₁ (.tensor b i₂)
local notation "𝐖" => CExpr.comp (𝐂) (.comp (𝐈) (𝐭))
local notation "𝐨" => o + leafCount (𝐂)
local notation "𝐯" => vb + nVars (𝐂) + nVars (𝐈)
local notation "𝐚" => o + leafCount (𝐂) + leafCount (𝐈)

/-- The left letter of the cup passes through the crossing and
enters the identity beside the child with the child's arm move. -/
theorem WireBands.rotWrapLeft (h : 𝐛 l (𝐖) o vb) (hact : ∀ t, act t 1 = 1)
    (hp : ∀ q ∈ ps, (portWordAt W q).length = 1)
    (hp₀ : (runTgt W i₀ o).length = p) (hid₁ : IsIdTree i₁) (hid₂ : IsIdTree i₂)
    (hfree : OccFree χ = true) (hχ : 𝐒 χ (𝐨) p 0 ps.length)
    (hs₁ : inLen W i₁ = ps.length) (hj : j < ps.length) :
    ∃ v, ((runTgt W i₁ (𝐚)).map Prod.fst)[j]? = some v ∧
      𝐰 (o + leafCount i₀ + 2*j,0) v (armMove T code act inProgram outP X W i₁ (.tensor b i₂) l y (𝐯) j) := by
  obtain ⟨a, _, ha, _, hstart, _⟩ := h.comp_left.tensor_right.bandCup hact hp j hj
  obtain ⟨x, z, hx, hz, hmid⟩ := hχ j hj
  have ha' : ((runTgt W (𝐂) o).map Prod.fst)[p+j]? = some a := by
    rw [runTgt, List.map_append, List.getElem?_append_right (by rw [List.length_map, hp₀]; omega),
      List.length_map, hp₀, Nat.add_sub_cancel_left]
    exact ha
  have hx' : ((runSrc W (.comp (𝐈) (𝐭)) (𝐨)).map Prod.fst)[p+j]? = some x := by
    rw [runSrc, runSrc, List.map_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]
    exact hx
  have hin := h.here ha' hx'
  rw [srcMoves, movesPerm_srcMoves_occFree T code act inProgram outP X W hact (𝐈)
    (by simp [OccFree, hfree, hid₂.occFree])] at hin
  rw [Nat.zero_add] at hz
  have hz' : ((runTgt W (𝐈) (𝐨)).map Prod.fst)[j]? = some z := by
    rw [runTgt, List.map_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hz).1]
    exact hz
  have hj' : j < inLen W i₁ := by rwa [hs₁]
  have hlen : j < ((runSrc W i₁ (𝐚)).map Prod.fst).length := by
    rwa [List.length_map, length_runSrc]
  obtain ⟨v, hu⟩ : ∃ v, ((runSrc W i₁ (𝐚)).map Prod.fst)[j]? = some v :=
    ⟨_, List.getElem?_eq_getElem hlen⟩
  refine ⟨v, by rw [← hid₁.ends W (𝐚)]; exact hu, (hstart.trans_one_left (hin.trans_one_left hmid)).trans_one_left ?_⟩
  have hv := h.comp_right.here hz'
    (by rw [runSrc, List.map_append, List.getElem?_append_left hlen]; exact hu :
      ((runSrc W (𝐭) (𝐚)).map Prod.fst)[j]? = some v)
  rw [movesPerm_srcMoves_tensor T code act inProgram outP X W _ _ _ _ _ _ hj',
    movesPerm_srcMoves_occFree T code act inProgram outP X W hact i₁ hid₁.occFree, one_mul] at hv
  exact hv

end SymPlGH.Paper.Section14Record
