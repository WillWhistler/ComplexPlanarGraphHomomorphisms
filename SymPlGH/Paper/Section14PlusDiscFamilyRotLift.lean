module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotEdges
public import SymPlGH.Paper.Section14PlusDiscFamilyRotWrapOut
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapBandAt

/-! The placement and right lift at each wrap of a rotated disc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite
open PlanarCounting.Statement (ExactFieldPresentation)

/-- Compute the variable base and right lift by descending the path. -/
theorem PosAtL.rot_subAt {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H]
    {outP : CExpr R₀.signature → H} {ρ l : H} {c f g : CExpr R₀.signature}
    {o i vb : ℕ} {p : List Step} (hp : PosAtL outP ρ c f o i vb l) (hs : compressedSub f p = some g) :
    ∃ i', PosAtL outP ρ c g (compressedBase f p o) i' (wireBaseV f p vb) (wireLift outP f p l) := by
  induction p generalizing f o i vb l with
  | nil =>
    simp only [compressedSub, Option.some.injEq] at hs
    subst g
    exact ⟨i, by simpa only [wireLift, compressedBase, wireBaseV] using hp⟩
  | cons s p ih =>
    cases f <;> cases s <;> simp only [compressedSub, reduceCtorEq] at hs
    all_goals simp only [wireLift, compressedBase, wireBaseV]
    all_goals first
      | exact ih hp.compL hs
      | exact ih hp.compR hs
      | exact ih hp.tens_l hs
      | exact ih hp.tens_r hs

variable {P : PlusData} {RT : RecordDatum P.L} {H : Type} [Group H]
  (T : LiftedLetters RT P.R.letters H) (Cat : PlusCatalogue P) (ws : WordProgram)
  (oR oL : Option (RotSide P))

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐨" => outPC T P.X (𝐖)
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term (𝐊) δ)
local notation "𝔻" => Disc Letter (Section14Composite.Piece P)
local notation "𝐒" => Option (RotSide P) × Option (RotSide P)
local notation "𝐈" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)
local notation "𝐏" pre:arg => wordPerm T.σ ((Cat.pws ws pre).map P.X.letterOf)
local notation "𝐋" => wireLift (𝐨)

/-- The empty identity of a singleton body leaves the lift unchanged. -/
theorem rotLift_local (w : Word) (e : Term Letter (Section14Composite.Piece P))
    (Δ : 𝔻) (p : List Step) (l : H) :
    𝐋 (𝐅 (.local w (some e) (.disc Δ .nil))) (.compR :: .tens_l :: p) l = 𝐋 (𝐅 Δ) p l := by
  change 𝐋 (𝐅 Δ) p (permLift (𝐨 (𝐈 [])) l) = _
  rw [rotOut_empty T P.X Cat ws]
  simp [permLift]

theorem rotLift_incl (Δ : 𝔻) (p : List Step) (l : H) :
    𝐋 (𝐅 (inclR oR oL (inclL Cat oR oL Δ))) (inclPre oR ++ inclPre oL ++ p) l = 𝐋 (𝐅 Δ) p l := by
  cases oR <;> cases oL <;>
    simp only [inclR, inclL, inclPre, List.cons_append, List.nil_append, rotLift_local]

theorem rotLift_adj (Δ : 𝔻) (p : List Step) (l : H) :
    𝐋 (𝐅 (adjL Cat oR oL (adjR Cat oR oL Δ))) (inclPre oL ++ inclPre oR ++ p) l = 𝐋 (𝐅 Δ) p l := by
  cases oR <;> cases oL <;>
    simp only [adjR, adjL, inclPre, List.cons_append, List.nil_append, rotLift_local]

theorem rotLift_seam (s : 𝐒) (Δ : 𝔻) (p : List Step) (l : H) :
    𝐋 (𝐅 (seamDisc Cat oR oL s Δ)) (seamPre s ++ p) l = 𝐋 (𝐅 Δ) p l := by
  obtain ⟨sR,sL⟩ := s
  cases sL <;> cases sR <;>
    simp only [seamDisc, adjL, inclL, seamAdjR, seamInclR, seamPre, inclPre,
      List.cons_append, List.nil_append, rotLift_local]

variable (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
  (hW : Cat.WordsListed ws)
include hσ hW

/-- The right identity at a wrap contributes the inverse port permutation. -/
theorem rotLift_wrap (q : ℕ × Bool) (Δ : 𝔻) (p : List Step) (l : H) :
    𝐋 (𝐅 (rotWrap Cat ws oR oL q Δ)) ([.compR, .compR, .tens_r, .tens_l] ++ p) l =
    𝐋 (𝐅 Δ) p (permLift ((𝐏 [q])⁻¹) l) := by
  have hw : Cat.Listed (Cat.pws ws [q]) := by
    simpa only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      PlusCatalogue.Listed] using PlusCatalogue.portWordAt_listed hW q
  change 𝐋 (𝐅 Δ) p (permLift (𝐨 (𝐈 (dualStr (𝐊) (Cat.pws ws [q])))) l) = _
  rw [rotOut_D T P.X hσ hw]

/-- Reading a wrap under the preceding wraps applies their prefix permutation. -/
theorem rotLift_wraps (ss : List (𝐒)) (pre : List (ℕ × Bool)) (q : ℕ × Bool)
    (suf : List (ℕ × Bool)) (Δ : 𝔻) (l : H) :
    𝐋 (𝐅 (rotWraps' Cat ws oR oL ss (pre ++ q :: suf) Δ)) (seamWrapSteps ss pre.length) l =
      permLift ((𝐏 pre)⁻¹) l := by
  induction pre generalizing ss l with
  | nil => simp [seamWrapSteps, wireLift, PlusCatalogue.pws, permLift]
  | cons p pre ih =>
    have hd : rotWraps' Cat ws oR oL ss ((p :: pre) ++ q :: suf) Δ =
        rotWrap Cat ws oR oL p (seamDisc Cat oR oL (ss.headD (none,none))
          (rotWraps' Cat ws oR oL ss.tail (pre ++ q :: suf) Δ)) := by
      cases pre <;> rfl
    have hp : Cat.pws ws (p :: pre) = Cat.pws ws [p] ++ Cat.pws ws pre := by
      simp [PlusCatalogue.pws]
    rw [hd, List.length_cons, seamWrapSteps, List.append_assoc,
      rotLift_wrap T Cat ws oR oL hσ hW, rotLift_seam, ih, hp, List.map_append, wordPerm_append]
    simp [permLift, mul_assoc]

theorem rotLift_edge (ss : List (𝐒)) {D pre suf : List (ℕ × Bool)} {q : ℕ × Bool}
    (dJ : 𝔻) (hs : D = pre ++ q :: suf) (l : H) :
    𝐋 (𝐅 (rotMidDisc Cat ws oR oL ss D dJ)) (rotEdgePath oR oL ss pre) l =
      permLift ((𝐏 pre)⁻¹) l := by
  rw [rotMidDisc, rotEdgePath, rotLift_incl, hs, rotLift_wraps T Cat ws oR oL hσ hW]

variable {T Cat ws oR oL} {ss : List (𝐒)} {D pre suf : List (ℕ × Bool)} {q : ℕ × Bool}
  {dJ : 𝔻} {c₁ c₂ : List Item} {o i vb : ℕ} {c : CExpr P.R.signature} {ρ l : H}

local notation "𝐄" => rotEdgeInside Cat ws oR oL ss pre suf dJ
local notation "𝐐" => rotPorts Cat ws c₁
local notation "𝐌" ps:arg => 𝐅 (rotMidDisc Cat ws oR oL ss ps dJ)
local notation "𝐁" ps:arg => rotEdgeBase Cat ws oR oL ss ps dJ pre o
local notation "𝐕" ps:arg => wireBaseV (𝐌 ps) (rotEdgePath oR oL ss pre) vb

/-- At the given split the right lift depends only on the preceding ports.
The first leaf is the one used in the output lookups at this wrap. -/
theorem PosAtL.rotLift_mid (hp : PosAtL (𝐨) ρ c (𝐌 D) o i vb l)
    (hs : D = pre ++ q :: suf) :
    ∃ i', PosAtL (𝐨) ρ c (𝐅 (rotWrap Cat ws oR oL q (𝐄))) (𝐁 D) i' (𝐕 D)
      (permLift ((𝐏 pre)⁻¹) l) := by
  obtain ⟨i',hi⟩ := hp.rot_subAt (rotEdge_sub Cat ws oR oL ss hW dJ hs)
  rw [rotLift_edge T Cat ws oR oL hσ hW ss dJ hs] at hi
  exact ⟨i',hi⟩

/-- The final pairing has the rotation in its first arm, preserving its right lift. -/
theorem PosAtL.rotLift (hp : PosAtL (𝐨) ρ c (𝐅 (rotDisc' Cat ws oR oL ss c₁ c₂ dJ)) o i vb l)
    (hs : (𝐐) = pre ++ q :: suf) :
    ∃ i', PosAtL (𝐨) ρ c (𝐅 (rotWrap Cat ws oR oL q (𝐄))) (𝐁 (𝐐)) i' (𝐕 (𝐐))
      (permLift ((𝐏 pre)⁻¹) l) := by
  have hm : PosAtL (𝐨) ρ c (𝐌 (𝐐)) o (i+1) vb l := hp.compL
  exact hm.rotLift_mid hσ hW hs

/-- The output hypothesis for the same selected child, including the last wrap
where no following seam occurs. -/
theorem rotLift_inside_out (oR oL : Option (RotSide P)) (ss : List (𝐒))
    (pre suf : List (ℕ × Bool)) {J : CExpr P.R.signature} (hJ : 𝐨 (𝐅 dJ) = 𝐨 J) :
    𝐨 (𝐅 (𝐄)) = (𝐏 suf)⁻¹ * 𝐨 J * (𝐏 suf) := by
  cases suf with
  | nil => exact rotOut_B T P.X hσ oR oL dJ hW [] [] hJ
  | cons p ps => exact rotOut_seamB T P.X hσ oR oL dJ hW (ss.drop pre.length) (p :: ps) hJ


end SymPlGH.Paper.Section14Record
