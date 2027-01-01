module

public import SymPlGH.Paper.Section14PlusDiscFamilyFrontSync
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapAt
public import SymPlGH.Paper.Section14PlusDiscFamilyRotLift

/-! # Bases and right lifts of a synchronized front segment -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" d:arg => flatten Cat ws (Disc.term (𝐊) d)
local notation "𝔻" => Disc Letter (Piece P)
variable {G₀ F₀ G F : 𝔻} {q₀ q : List Step} {i : ℕ}

theorem FrontSync.base (h : FrontSync (𝐊) G₀ q₀ F₀ i G q F) (o : ℕ) :
    compressedBase (𝐅 G) q o = compressedBase (𝐅 G₀) q₀ o := by
  induction h generalizing o with
  | self => simp only [compressedBase]
  | left _ _ _ ih | right _ _ _ ih | seam _ _ _ ih | wrap _ _ _ _ ih | pad _ _ _ _ ih =>
    simp only [cupFrame, Disc.term, Body.term, flatten, compressedBase]
    exact ih _

theorem FrontSync.baseV (h : FrontSync (𝐊) G₀ q₀ F₀ i G q F) (v : ℕ) :
    wireBaseV (𝐅 G) q v = wireBaseV (𝐅 G₀) q₀ v := by
  induction h generalizing v with
  | self => simp only [wireBaseV]
  | left _ _ _ ih | right _ _ _ ih | seam _ _ _ ih | wrap _ _ _ _ ih | pad _ _ _ _ ih =>
    simp only [cupFrame, Disc.term, Body.term, flatten, wireBaseV]
    exact ih _

variable {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} (code : RT.Perms ↪ Fin d) {act : H → RT.Perms → RT.Perms}
  (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
  (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)

local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐞" => flatten Cat ws (.ident [])

include code hact hone hσ

/-- A right sibling contributes the same permutation after insertions.
A new group of cups on the right contributes the identity. -/
theorem FrontSync.lift (h : FrontSync (𝐊) G₀ q₀ F₀ i G q F)
    (hd : PartsDen Cat ws (G.term (𝐊))) (l : H) :
    wireLift (𝐎) (𝐅 G) q l = wireLift (𝐎) (𝐅 G₀) q₀ l := by
  induction h generalizing l with
  | self => simp only [wireLift]
  | @left D a b c F J p r i τ w _ hc ih =>
    have ha : FamDiscAt (cupFrame w a c) [.tens_l] a := .body (.disc .self)
    have hC : FamDiscAt (cupFrame w a c) [.tens_r, .tens_l] c := .body (.discR (.disc .self))
    have hb : BendsListed Cat (c.term (𝐊)) :=
      BendsListed.of_targets Cat (fun x hx => ((hC.partsDen hd).1 x hx).2.2)
    have ho := (hc.forget.agree (code := code) hact hone hσ hb).output
    change wireLift (𝐎) (𝐅 a) r (permLift (𝐎 (.tensor (𝐅 c) (𝐞))) l) =
      wireLift (𝐎) (𝐅 D) p (permLift (𝐎 (.tensor (𝐅 b) (𝐞))) l)
    rw [outPC_tensor, outPC_tensor, ho]
    exact ih (ha.partsDen hd) _
  | @right D b F J p r i w a _ ih =>
    have hb : FamDiscAt (cupFrame w a b) [.tens_r, .tens_l] b := .body (.discR (.disc .self))
    simp only [cupFrame, Disc.term, Body.term, flatten, wireLift]
    exact ih (hb.partsDen hd) _
  | @seam D a F J p r i w u _ ih =>
    have ha : FamDiscAt (.local w (some u) (.disc a .nil)) [.compR, .tens_l] a := .bodyL (.disc .self)
    simp only [Disc.term, Body.term, flatten, wireLift]
    exact ih (ha.partsDen hd) _
  | @wrap D a F J p r i w Y u _ ih =>
    have ha : FamDiscAt (.wrap w Y u a) [.compR, .compR, .tens_r, .tens_l] a := .wrap .self
    simp only [Disc.term, flatten, wireLift]
    exact ih (ha.partsDen hd) _
  | @pad D a F J p r i w b _ hb ih =>
    have ha : FamDiscAt (cupFrame w a b) [.tens_l] a := .body (.disc .self)
    have hB : FamDiscAt (cupFrame w a b) [.tens_r, .tens_l] b := .body (.discR (.disc .self))
    have hu := (cupImg_blank code hact hone hσ hb (hB.partsDen hd)).tensor (blank_emptyId Cat ws T)
    change wireLift (𝐎) (𝐅 a) r (permLift (𝐎 (.tensor (𝐅 b) (𝐞))) l) = _
    rw [hu.2.1]
    simpa only [permLift, inv_one, one_mul] using ih (ha.partsDen hd) l

/-- Locate the current child using the bases and lift read on the original path. -/
theorem FrontSync.posAtL (h : FrontSync (𝐊) G₀ q₀ F₀ i G q F)
    (hd : PartsDen Cat ws (G.term (𝐊)))
    {ρ l : H} {c : CExpr P.R.signature} {o t v : ℕ}
    (hp : PosAtL (𝐎) ρ c (𝐅 G) o t v l) :
    ∃ t', PosAtL (𝐎) ρ c (𝐅 F) (compressedBase (𝐅 G₀) q₀ o) t'
      (wireBaseV (𝐅 G₀) q₀ v) (wireLift (𝐎) (𝐅 G₀) q₀ l) := by
  have hs : compressedSub (𝐅 G) q = some (𝐅 F) := compressedSub_flatten (FamDiscAt.sub h.seg.fam)
  obtain ⟨t', ht⟩ := hp.rot_subAt hs
  rw [h.base o, h.baseV v, h.lift code hact hone hσ hd l] at ht
  exact ⟨t', ht⟩


end SymPlGH.Paper.Section14Composite
