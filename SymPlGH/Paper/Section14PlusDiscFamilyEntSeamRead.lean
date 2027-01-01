module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntSeamAt
public import SymPlGH.Paper.Section14PlusDiscFamilyEntInclLeaf
public import SymPlGH.Paper.Section14PlusDiscRotSidesPlaced

/-! # Typed entries of the intermediate side inclusions -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {Cat : PlusCatalogue P} {ws : WordProgram}
  {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
  {c₁ c₂ : List Item} {dJ G : Disc Letter (Section14Composite.Piece P)}
  {d : ℕ} (code : RT.Perms ↪ Fin d) {act : H → RT.Perms → RT.Perms}
  (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
  (hW : Cat.WordsListed ws)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐨" => outPC T P.X (𝐖)
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term (𝐊) δ)
local notation "𝐏" pre:arg => wordPerm T.σ ((Cat.pws ws pre).map P.X.letterOf)
local notation "𝐔" => rotPorts Cat ws c₁
local notation "𝐌" => rotMidDisc Cat ws oR oL ss 𝐔 dJ
local notation "𝐍" => (portLens (𝐖) (Cat.ports ws c₁)).sum

variable {π : Type} {isDisc : π → Bool}
  {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}
  {E₀ E : List (List Step × List Letter × (List Step × ℕ × π))} {σ : ℕ → ℕ}
  {c : CExpr P.R.signature} {ρ l : H} {o i v : ℕ}

local notation "𝐃" => rotDisc' Cat ws oR oL ss c₁ c₂ dJ
local notation "𝐢" => inPC T P.X (𝐖)
local notation "𝐄" => LeafEntry T (𝐢) (𝐨) P.X (𝐖) ρ c 0
local notation "𝐒" => ss.getD (m-1) (none,none)
local notation "𝐘" => (inclPre oR ++ inclPre oL ++ seamWrapSteps ss (m-1)) ++
  [Step.compR, Step.compR, Step.tens_r, Step.tens_l]
local notation "𝐀" b:arg => seamDisc Cat oR oL (𝐒) b
local notation "𝔻" => Disc Letter (Section14Composite.Piece P)

variable {m M : ℕ} {sp s : RotSide P}

private theorem entSeamOrigin (hm : 0 < m) (hm' : m < (𝐔).length) (c₂ : List Item) (o : ℕ) :
    ∃ a, ∀ p : List Step, compressedBase (𝐅 (𝐃)) (rotSeamPath oR oL ss m ++ p) o =
      compressedBase (𝐅 (𝐀 a)) p (compressedBase (𝐅 (𝐌)) (𝐘) o) := by
  obtain ⟨q,a,hf⟩ := rotWraps'_seamAt Cat ws oR oL ss (𝐔)
    (adjL Cat oR oL (adjR Cat oR oL dJ)) (m-1) (by omega)
  have h0 := rotPlaced_incl Cat oR oL hf
  have h1 : FamDiscAt (𝐌) (𝐘) (𝐀 a) := h0.trans' (.wrap .self)
  have hh : compressedSub (𝐅 (𝐌)) (𝐘) = some (𝐅 (𝐀 a)) :=
    compressedSub_flatten (FamDiscAt.sub h1)
  refine ⟨a, fun p => ?_⟩
  rw [← compressedBase_append_at p hh]
  simp only [rotSeamPath, rotWrapPath, List.append_assoc, List.cons_append, List.nil_append]
  rfl

private theorem entSeamLocalR {sL : Option (RotSide P)} (a b : 𝔻)
    (hσc : ∀ s b, T.σ (P.X.letterOf (Cat.colourLetter s b)) = 1)
    (hp : PosAtL (𝐨) ρ c (𝐅 (seamDisc Cat oR oL (some sp,sL) b)) o i v l) :
    ∃ i' v', PosAtL (𝐨) ρ c sp.incl.expr
      (compressedBase (𝐅 (seamDisc Cat oR oL (some sp,sL) a))
        (inclPre sL ++ inclPre sL ++ inclPre (some sp) ++ [.compL,.tens_l]) o) i' v' l := by
  let p := inclPre sL ++ inclPre sL ++ inclPre (some sp) ++ [.compL,.tens_l]
  have hsub : compressedSub (𝐅 (seamDisc Cat oR oL (some sp,sL) b)) p = some sp.incl.expr := by
    cases sL <;> simp only [p,seamDisc,adjL,inclL,seamAdjR,seamInclR,inclPre,List.nil_append,
      List.cons_append,Disc.term,Body.term,flatten,compressedSub]
  have hw : wireLift (𝐨) (𝐅 (seamDisc Cat oR oL (some sp,sL) b)) p l = l := by
    cases sL <;>
      simp only [p,seamDisc,adjL,inclL,seamAdjR,seamInclR,inclPre,List.nil_append,
        List.cons_append,rotLift_local] <;>
      simp only [Disc.term,flatten,wireLift,entOut_sideColours ws hσc,permLift,inv_one,one_mul]
  obtain ⟨i',hi⟩ := hp.rot_subAt hsub
  rw [hw] at hi
  have he : compressedBase (𝐅 (seamDisc Cat oR oL (some sp,sL) b)) p o =
      compressedBase (𝐅 (seamDisc Cat oR oL (some sp,sL) a)) p o := by
    cases sL <;> simp only [p,seamDisc,adjL,inclL,seamAdjR,seamInclR,inclPre,List.nil_append,
      List.cons_append,Disc.term,Body.term,flatten,compressedBase]
  rw [he] at hi
  exact ⟨i',_,hi⟩

private theorem entSeamLocalL {sR : Option (RotSide P)} (a b : 𝔻)
    (hp : PosAtL (𝐨) ρ c (𝐅 (seamDisc Cat oR oL (sR,some sp) b)) o i v l) :
    ∃ i' v', PosAtL (𝐨) ρ c sp.incl.expr
      (compressedBase (𝐅 (seamDisc Cat oR oL (sR,some sp) a))
        (inclPre (some sp) ++ [.compL,.tens_r]) o) i' v' l := by
  let p := inclPre (some sp) ++ [.compL,.tens_r]
  have hsub : compressedSub (𝐅 (seamDisc Cat oR oL (sR,some sp) b)) p = some sp.incl.expr := by
    simp only [p,seamDisc,adjL,inclL,inclPre,List.cons_append,List.nil_append, Disc.term,Body.term,flatten,compressedSub]
  have hw : wireLift (𝐨) (𝐅 (seamDisc Cat oR oL (sR,some sp) b)) p l = l := by
    simp only [p,seamDisc,adjL,inclL,inclPre,List.nil_append,List.cons_append,rotLift_local]
    simp only [Disc.term,flatten,wireLift]
  obtain ⟨i',hi⟩ := hp.rot_subAt hsub
  rw [hw] at hi
  have he : compressedBase (𝐅 (seamDisc Cat oR oL (sR,some sp) b)) p o =
      compressedBase (𝐅 (seamDisc Cat oR oL (sR,some sp) a)) p o := by
    simp only [p,seamDisc,adjL,inclL,inclPre,List.nil_append,
      List.cons_append,Disc.term,Body.term,flatten,compressedBase]
  rw [he] at hi
  exact ⟨i',_,hi⟩

include code hact hone hW

variable (hm : 0 < m) (hm' : m < (𝐔).length)
    (hv : (𝐌).Valid (𝐊)) (hd : PartsDen Cat ws (G.term (𝐊)))
    (hD : DiscAfterE (𝐊) isDisc splitAt cutAt (2 * 𝐍) (𝐌) E₀ G E σ)
    (hp : PosAtL (𝐨) ρ c (𝐅 G) o i v l)
    (h : EntBankLaws Cat T)
    (hσc : ∀ s b, T.σ (P.X.letterOf (Cat.colourLetter s b)) = 1)
    (hM : Cat.bank M)
include hm hm' hv hd hD hp h hM

include hσc in
theorem entSeamReadR (hsp : (𝐒).1 = some sp) (hf : RotInclForm Cat ws sp)
    (hs : sp.incl.src = [(M,true)]) (ho : oR = some s) :
    (𝐄) (readTarget (𝐅 (𝐃)) o (rotSideSIR oR oL ss (𝐔).length m))
      (T.lo (permLift ((𝐏 ((𝐔).take m))⁻¹) l) (P.X.letterOf (M,true))) := by
  subst oR
  obtain ⟨a,ha⟩ := entSeamOrigin (oR := some s) (oL := oL) (ss := ss) (dJ := dJ) hm hm' c₂ o
  obtain ⟨b,i',v',hb⟩ := rotEnt_seamAt code hact hone h.dual hW hm hm' hv hd hD hp
  simp only [rotSideSIR, Nat.ne_of_gt hm, hm', ↓reduceIte, readTarget, Nat.add_zero]
  rw [List.append_assoc, List.append_assoc, List.append_assoc, ha]
  generalize hss : ss.getD (m-1) (none,none) = st at hsp hb ⊢
  obtain ⟨sR,sL⟩ := st
  change sR = some sp at hsp
  subst sR
  obtain ⟨_,_,hpos⟩ := entSeamLocalR a b hσc hb
  simp only [List.append_assoc] at hpos ⊢
  exact entInclLeaf h hM hf hs hpos

theorem entSeamReadL (hsp : (𝐒).2 = some sp) (hf : RotInclForm Cat ws sp)
    (hs : sp.incl.src = [(M,true)]) (ho : oL = some s) :
    (𝐄) (readTarget (𝐅 (𝐃)) o (rotSideSIL oR oL ss (𝐔).length m))
      (T.lo (permLift ((𝐏 ((𝐔).take m))⁻¹) l) (P.X.letterOf (M,true))) := by
  subst oL
  obtain ⟨a,ha⟩ := entSeamOrigin (oR := oR) (oL := some s) (ss := ss) (dJ := dJ) hm hm' c₂ o
  obtain ⟨b,i',v',hb⟩ := rotEnt_seamAt code hact hone h.dual hW hm hm' hv hd hD hp
  simp only [rotSideSIL, Nat.ne_of_gt hm, hm', ↓reduceIte, readTarget, Nat.add_zero]
  rw [List.append_assoc, ha]
  generalize hss : ss.getD (m-1) (none,none) = st at hsp hb ⊢
  obtain ⟨sR,sL⟩ := st
  change sL = some sp at hsp
  subst sL
  obtain ⟨_,_,hpos⟩ := entSeamLocalL a b hb
  exact entInclLeaf h hM hf hs hpos


end SymPlGH.Paper.Section14Record
