module

public import SymPlGH.Paper.Section14PlusDiscFamilyWireSlice
public import SymPlGH.Paper.Section14PlusDiscFamilyBandCup
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupTree

/-!
# The reflected letter of the cup of a rotation wrap (Lemma 14.47)

The reflected leg of the cup of a rotation wrap reaches the corresponding reversed slot of the rightmost identity
tree; at the second join both intervening arms are skipped (`WireBands.rotWrapRight`).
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


/-- The reflected leg of a cup reaches the corresponding reversed slot of the
rightmost identity tree. At the second join both intervening arms are skipped. -/
theorem WireBands.rotWrapRight (h : 𝐛 l (𝐖) o vb) (hact : ∀ t, act t 1 = 1)
    (hp : ∀ q ∈ ps, (portWordAt W q).length = 1)
    (hp₀ : (runTgt W i₀ o).length = p)
    (_hid₁ : IsIdTree i₁) (hid₂ : IsIdTree i₂)
    (hfree : OccFree χ = true) (hχs : (runSrc W χ (𝐨)).length = p + ps.length)
    (hχt : (runTgt W χ (𝐨)).length = ps.length + p)
    (hs₁ : inLen W i₁ = ps.length) (hs₂ : inLen W i₂ = ps.length) (hb : inLen W b = p)
    (hj : j < ps.length) :
    ∃ v, ((runTgt W i₂ ((𝐚) + leafCount i₁ + leafCount b)).map Prod.fst)[ps.length - 1 - j]? = some v ∧
      𝐰 (o + leafCount i₀ + 2 * j, 0) v 1 := by
  obtain ⟨_, u, _, hu, _, wu⟩ := h.comp_left.tensor_right.bandCup hact hp j hj
  let r := ps.length - 1 - j
  let N := p + ps.length + r
  have hr : r < ps.length := by omega
  have pick (a : ℕ) : ∃ v, ((runSrc W i₂ a).map Prod.fst)[r]? = some v := by
    have hlt : r < ((runSrc W i₂ a).map Prod.fst).length := by
      rw [List.length_map, length_runSrc, hs₂]
      exact hr
    exact ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨u₁, hm₁⟩ := pick ((𝐨) + leafCount χ)
  obtain ⟨v, hm₂⟩ := pick ((𝐚) + leafCount i₁ + leafCount b)
  have ha : ((runTgt W (𝐂) o).map Prod.fst)[N]? = some u := by
    rw [runTgt, List.map_append, List.getElem?_append_right (by rw [List.length_map, hp₀]; omega),
      List.length_map, hp₀, show N - p = ps.length + r by omega]
    exact hu
  have h₁ : ((runSrc W (.comp (𝐈) (𝐭)) (𝐨)).map Prod.fst)[N]? = some u₁ := by
    rw [runSrc, runSrc, List.map_append, List.getElem?_append_right (by rw [List.length_map, hχs]; omega),
      List.length_map, hχs, show N - (p + ps.length) = r by omega]
    exact hm₁
  have mu := h.here ha h₁
  have hI : OccFree (𝐈) = true := by simp only [OccFree, hfree, hid₂.occFree, Bool.and_self]
  rw [srcMoves, movesPerm_srcMoves_occFree T code act inProgram outP X W hact (𝐈) hI] at mu
  have ht : ((runTgt W (𝐈) (𝐨)).map Prod.fst)[N]? = some u₁ := by
    rw [runTgt, List.map_append, List.getElem?_append_right (by rw [List.length_map, hχt]; omega),
      List.length_map, hχt, show N - (ps.length + p) = r by omega, ← hid₂.ends W]
    exact hm₁
  have hv : ((runSrc W (𝐭) (𝐚)).map Prod.fst)[N]? = some v := by
    rw [runSrc, runSrc, List.map_append, List.getElem?_append_right (by rw [List.length_map, length_runSrc, hs₁]; omega),
      List.length_map, length_runSrc, hs₁, List.map_append,
      List.getElem?_append_right (by rw [List.length_map, length_runSrc, hb]; omega),
      List.length_map, length_runSrc, hb, show N - ps.length - p = r by omega]
    exact hm₂
  have mv := h.comp_right.here ht hv
  have hn₁ : ¬ N < inLen W i₁ := by omega
  have hn₂ : ¬ N - inLen W i₁ < inLen W b := by omega
  simp only [srcMoves, hn₁, hn₂, ↓reduceIte] at mv
  rw [movesPerm_srcMoves_occFree T code act inProgram outP X W hact i₂ hid₂.occFree] at mv
  refine ⟨v, ?_, ?_⟩
  · rw [← hid₂.ends W]
    exact hm₂
  · simpa only [one_mul] using (wu.trans mu).trans mv


end SymPlGH.Paper.Section14Record
