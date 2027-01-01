module

public import SymPlGH.Paper.Section14PlusDiscRotHalves
public import SymPlGH.Paper.Section14RecordPlusValueNodes

/-!
# The port bands of the map of a rotated form (Lemma 14.47)

The side expressions come from identities and inverse transports. Even when
a side retains its given expression, its occurrences read trivially.
For the second band the only surviving move on the port positions is
the entry of the dual ports under the middle map and the final identities.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Sides

variable {P : PlusData} {Cat : PlusCatalogue P}

/-- The expansion of either side node of a rotation has no occurrences. -/
theorem occless_rotSide {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit}
    {r : Record} {t p : ℕ} {x : CExpr P.R.signature}
    (hside : r.exprs[t]? = some (.ident p) ∨ ∃ w, r.exprs[t]? = some (.transport p w true))
    (hx : r.plusAt Cat leg K t = some x) : Occless x := by
  have ht : t < r.exprs.length := by
    by_contra! h
    rw [List.getElem?_eq_none h] at hside
    simp at hside
  rw [List.getElem?_eq_getElem ht] at hside
  rw [plusAt_eq Cat leg K r t ht] at hx
  rcases hside with he | ⟨w, he⟩
  · rw [Option.some.inj he, PlusCatalogue.nodePlus] at hx
    cases hx
    trivial
  · rw [Option.some.inj he, PlusCatalogue.nodePlus] at hx
    dsimp only at hx
    split at hx <;> (try split_ifs at hx) <;> cases hx <;> simp [Occless]

/-- The sides of the rotation, including both identity factors. -/
theorem occless_rotG (Cat : PlusCatalogue P) (ws : WordProgram) (D : List (ℕ × Bool)) (ok : Bool)
    (r l lt rt : List Item) {xR xL : CExpr P.R.signature} (hR : Occless xR) (hL : Occless xL) :
    Occless (.comp (.tensor (Cat.idPorts ws (Cat.ports ws r)) (Cat.sideE ws D ok l lt xL))
      (.tensor (Cat.sideE ws D ok r rt xR) (Cat.idPorts ws (Cat.ports ws lt)))) :=
  ⟨⟨occless_idPorts Cat ws _, occless_sideE Cat ws D ok l lt hL⟩,
    occless_sideE Cat ws D ok r rt hR, occless_idPorts Cat ws _⟩

end Sides

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ}
  {cD : CExpr R₀.signature} {yT yD : List (Fin d)}
  {S Cq G P₁ Q J P Dd : CExpr R₀.signature} {o vb : ℕ} {l : H}
  {k : ℕ} {a b : ℕ × ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐰" => WireMove T code act inProgram outP X ws passes 1 cD yD
local notation "𝐬" => srcMoves T code act inProgram outP X ws
local notation "𝐨𝐁" => o + leafCount (CExpr.tensor S Cq)
local notation "𝐨𝐂" => o + leafCount (CExpr.tensor S Cq) + leafCount (CExpr.tensor G P₁)
local notation "𝐯𝐁" => vb + nVars (CExpr.tensor S Cq)
local notation "𝐯𝐂" => vb + nVars (CExpr.tensor S Cq) + nVars (CExpr.tensor G P₁)
local notation "𝐂" => CExpr.comp (.tensor Q (.tensor J P)) Dd
local notation "𝐁" => CExpr.comp (.tensor G P₁) 𝐂

/-- For entry into the first layer of sides, only the moves at the given input of G matter. -/
theorem rotPorts_band1_of_src (hact : ∀ t, act t 1 = 1) (hP₁ : Occless P₁)
    (hG : k < inLen ws G → ∀ m ∈ 𝐬 (permLift (outP P₁) l) G 𝐯𝐁 yT k, m.1 = 1)
    (hm : lm a = lm b) :
    𝐰 (lm a) (lm b) (movesPerm (𝐬 l 𝐁 𝐯𝐁 yT k)) := by
  have he : movesPerm (𝐬 l 𝐁 𝐯𝐁 yT k) = 1 := by
    rw [srcMoves]
    by_cases hk : k < inLen ws G
    · apply movesPerm_of_fst_one
      simp only [srcMoves, hk, ↓reduceIte]
      intro m h
      rcases List.mem_cons.mp h with rfl | h
      · exact topCL_eq_one_of_labelsOne hact P₁ _ l (labelsOne_of_occless code P₁ _ hP₁)
      · exact hG hk m h
    · rw [srcMoves_tensor_right _ _ _ _ _ (Nat.le_of_not_gt hk)]
      exact movesPerm_srcMoves_of_labelsOne hact l P₁ _ yT _ (labelsOne_of_occless code P₁ _ hP₁)
  rw [he]
  exact WireMove.of_eq hm

/-- Matching port images in the first band give the desired move when G reads only unit labels. -/
theorem rotPorts_band1 (hact : ∀ t, act t 1 = 1) (hP₁ : Occless P₁)
    (hG : LabelsOne code G ((yT.drop 𝐯𝐁).take (nVars G))) (hm : lm a = lm b) :
    𝐰 (lm a) (lm b) (movesPerm (𝐬 l 𝐁 𝐯𝐁 yT k)) :=
  rotPorts_band1_of_src hact hP₁ (fun _ => srcMoves_fst_of_labelsOne hact _ G _ yT k hG) hm

theorem rotPorts_band1_occless (hact : ∀ t, act t 1 = 1) (hP₁ : Occless P₁)
    (hG : Occless G) (hm : lm a = lm b) :
    𝐰 (lm a) (lm b) (movesPerm (𝐬 l 𝐁 𝐯𝐁 yT k)) :=
  rotPorts_band1 hact hP₁ (labelsOne_of_occless code G _ hG) hm

/-- Entry after the source of G needs no condition on G. -/
theorem rotPorts_band1_P (hact : ∀ t, act t 1 = 1) (hP₁ : Occless P₁)
    (hk : (runSrc ws G 𝐨𝐁).length ≤ k) (hm : lm a = lm b) :
    𝐰 (lm a) (lm b) (movesPerm (𝐬 l 𝐁 𝐯𝐁 yT k)) := by
  rw [length_runSrc] at hk
  exact rotPorts_band1_of_src hact hP₁ (fun h => (Nat.not_lt.mpr hk h).elim) hm

/-- Entry into the trailing identities of the second band skips both Q and J. -/
theorem rotPorts_band2_P (hact : ∀ t, act t 1 = 1) (hP : Occless P)
    (hk : (runSrc ws Q 𝐨𝐂).length + (runSrc ws J (𝐨𝐂 + leafCount Q)).length ≤ k)
    (hm : lm a = lm b) :
    𝐰 (lm a) (lm b) (movesPerm (𝐬 l 𝐂 𝐯𝐂 yT k)) := by
  rw [length_runSrc, length_runSrc] at hk
  have hkQ : inLen ws Q ≤ k := by omega
  have hkJ : inLen ws J ≤ k - inLen ws Q := by omega
  rw [srcMoves, srcMoves_tensor_right _ _ _ _ _ hkQ, srcMoves_tensor_right _ _ _ _ _ hkJ,
    movesPerm_srcMoves_of_labelsOne hact _ P _ _ _ (labelsOne_of_occless code P _ hP)]
  exact WireMove.of_eq hm

/-- On the dual ports of the second band only the move under J tensor P remains. -/
theorem rotPorts_band2_Q (hact : ∀ t, act t 1 = 1) (hQ : Occless Q)
    (hk : k < (runSrc ws Q 𝐨𝐂).length)
    (hw : 𝐰 (lm a) (lm b) (armMove T code act inProgram outP X ws Q (.tensor J P) l yT 𝐯𝐂 k)) :
    𝐰 (lm a) (lm b) (movesPerm (𝐬 l 𝐂 𝐯𝐂 yT k)) := by
  rw [length_runSrc] at hk
  rw [srcMoves, movesPerm_srcMoves_tensor_occless hact _ hQ _ _ hk]
  exact hw

/-- The cap and remaining identities of the third band have no occurrences. -/
theorem rotPorts_band3 (hact : ∀ t, act t 1 = 1) (hD : Occless Dd) (hm : lm a = lm b) :
    𝐰 (lm a) (lm b) (movesPerm (𝐬 l Dd (𝐯𝐂 + nVars (CExpr.tensor Q (.tensor J P))) yT k)) := by
  rw [movesPerm_srcMoves_of_labelsOne hact _ Dd _ _ _ (labelsOne_of_occless code Dd _ hD)]
  exact WireMove.of_eq hm


end SymPlGH.Paper.Section14Record
