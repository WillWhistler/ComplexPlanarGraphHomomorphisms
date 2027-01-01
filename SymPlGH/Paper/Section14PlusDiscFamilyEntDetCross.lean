module

public import SymPlGH.Paper.Section14PlusDetachedCrossInv
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetArms
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetStrand
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetMap

/-! # The typed letters across the wraps at a detached crossing -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
section Inv

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  (ext : ExtLetterEs) (extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr P.R.signature → H)
  (X : CompressedExpansion P.R.signature) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (U : ℕ × ℕ → Prop)
  (yT yD : List (Fin d)) (Δr : Disc Letter (Section14Composite.Piece P))

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)

variable {s : Bool} {q : ℕ × Bool} {cj : CExpr P.R.signature}

local notation "𝐘d" => ((q.1, !q.2) : ℕ × Bool)
local notation "𝐂₁" => CExpr.tensor (S := P.R.signature) (.identity (Cat.colourPort r.program s false)) (.cup q)
local notation "𝐂₂" => CExpr.tensor (S := P.R.signature) (Cat.crossRight r.program s false [q]) (.identity 𝐘d)
local notation "𝐂₃" => CExpr.tensor (S := P.R.signature) (.identity q) (.tensor cj (.identity 𝐘d))
local notation "𝐭𝐦" => CExpr.comp 𝐂₁ (.comp 𝐂₂ 𝐂₃)

variable {Cat K r leg cands ext extMap T act inProgram outP X U Δr}

set_option maxHeartbeats 2200000 in
theorem Record.detPartEnt_crossing (code : RT.Perms ↪ Fin d)
    (hX : X = P.X) (hinP : inProgram = inPC T X (𝐖)) (houtP : outP = outPC T X (𝐖))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdualL : ∀ (m : H) (y : Letter),
      T.lo (T.σ (P.X.letterOf y) * m) (P.X.letterOf (dualLetter y)) = RT.dual (T.lo m (P.X.letterOf y)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hσc : ∀ s b, T.σ (P.X.letterOf (Cat.colourLetter s b)) = 1)
    (hW : Cat.WordsListed r.program)
    (hd : PartsDen Cat r.program (Δr.term 𝐊))
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hUl : ∀ x, U x → LeafLet (𝐖) (Record.plusD Cat K r) 0 x)
    {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v))
    {rs : List (ℕ × Bool)} {Dc : Disc Letter (Section14Composite.Piece P)} {oT : ℕ}
    {im imc : ℕ × ℕ → Option DImg} (hq : q.1 < Cat.n1 r.program)
    (hrsW : blocksW Cat r.program rs = portWordAt (𝐖) q)
    (him : ∀ x, im x = detCrossImg Cat r.program s q rs [] oT (leafCount cj)
      (fun x => (imc x).map (dimgPre (p36WrapSteps rs.length))) x)
    (hc : Record.DetPartEnt Cat K r leg cands ext extMap T inProgram outP X U Δr cj Dc (oT + 16)
      imc) :
    Record.DetPartEnt Cat K r leg cands ext extMap T inProgram outP X U Δr 𝐭𝐦
      (crossWraps Cat r.program s rs Dc) oT im := by
  subst hX hinP houtP
  have hEc : ∀ e ∈ detSubEntries Cat r cj Dc (oT + 16) imc,
      e ∈ innerEs rs.length (detSubEntries Cat r 𝐭𝐦 (crossWraps Cat r.program s rs Dc) oT im) :=
    detSubEntries_child Cat r _ cj _ Dc oT (oT + 16) rs.length im imc (by omega)
      (by rw [leafCount_crossing]; omega) letterBound_crossing
      (fun x h1 h2 => by rw [him x, detCrossImg_inner_eq h1 h2])
      (fun q' => crossWraps_sub_inner Cat r.program s Dc q' rs)
  intro iT vbT lT hT Pth F σ E' hl iD vbD lD hD hll
  subst hll
  obtain ⟨Ws, Fc, Ec', σc, h⟩ := detWrapsB_hist Cat r.program s Dc rs hl.2.1
  obtain ⟨E0, hlc⟩ := Record.detSubLink_child hEc hl h
  have hsubF := compressedSub_flatten (Cat := Cat) (ws := r.program) (FamDiscAt.sub (K := 𝐊) hl.1)
  obtain ⟨⟨ic, hPc⟩, hout, harm⟩ :=
    DetWrapsB.entArmsAt code hact hone hσ hW h (hl.1.partsDen hd) _ _ _ _ hD
  rw [← compressedBase_append_of _ _ _ _ _ hsubF, hrsW, ← lift_dualPort hσ] at hPc
  have hT3 := hT.compR.compR.tens_r.tens_l
  have eo : oT + leafCount 𝐂₁ + leafCount 𝐂₂ + leafCount (CExpr.identity (S := P.R.signature) q) = oT + 16 := by
    simp only [leafCount, leafCount_crossRight1]
  have ev : vbT + nVars 𝐂₁ + nVars 𝐂₂ + nVars (CExpr.identity (S := P.R.signature) q) = vbT := by
    simp [nVars, CExpr.varKinds, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv,
      PlusCatalogue.crossProgram, PlusCatalogue.idPorts]
  rw [eo, ev] at hT3
  obtain ⟨hJ, hJo⟩ := hc _ _ _ hT3 _ _ _ _ hlc _ _ _ hPc rfl
  refine ⟨?_, ?_⟩
  · intro x b hx hb
    obtain ⟨hlo, hhi⟩ := leafEntry_bounds hb
    by_cases hmid : oT + 16 ≤ x.1 ∧ x.1 < oT + 16 + leafCount cj
    · exact hJ x b (entDetInner hx hmid.1 hmid.2) (entDetChild hb hmid.1 hmid.2)
    rw [leafCount_crossing] at hhi
    obtain ⟨a, u, hs, -, hmap⟩ := Record.entDetMap hU hUl hext hap hg hq hrsW him hT.posAt hl h x hx
      (entLeafLet hb) hlo (by omega)
    obtain ⟨b', hb', hsort⟩ := entDetStrand hσ hdualL hds hσc hq hs hb
    refine ⟨b', ?_, hsort⟩
    rw [hmap]
    have hu := harm u
    rw [hrsW] at hu
    cases a
    · exact hu.1 _ hb'
    · refine hu.2 _ ?_
      rw [hout, hrsW]
      simp only [outPC_tensor, out_dualPort hσ, hJo, leftLift, permLift, mul_inv_rev,
        mul_assoc, ite_true] at hb' ⊢
      exact hb'
  · rw [outPC_comp, outPC_comp, outPC_tensor, outPC_tensor, out_dualPort hσ, hJo, hout, hrsW, outPC_identity]

end Inv
end SymPlGH.Paper.Section14Record
