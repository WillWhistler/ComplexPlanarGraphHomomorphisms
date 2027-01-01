module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarOne
public import SymPlGH.Paper.Section14PlusDiscFamilyVarActive
public import SymPlGH.Paper.Section14PlusDiscRotSidesPortFacts

/-! # The placement data for the rotated simulation -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg legS : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}
  {oR oL : Option (Section14Composite.RotSide P)}
  {ss : List (Option (Section14Composite.RotSide P) × Option (Section14Composite.RotSide P))}
  {cJ cR cL cLt cRt : List Item × List Item} {dJ : Disc Letter (Section14Composite.Piece P)}
  {xR xL : CExpr P.R.signature}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)
local notation "𝐜𝐓" => Record.plusD Cat K r
local notation "𝐜𝐃" => flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δr)
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐥𝐦" => Record.letterMapD' Cat K r (Record.discLeg Cat K r) cands ext g 𝐜𝐃
local notation "𝐄" => (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext r.rootNode 0).1
local notation "𝐱" => Record.xAt Cat K r j
local notation "𝐩𝐬" => Cat.ports r.program cJ.1
local notation "𝐫𝐬" => Cat.ports r.program cJ.2
local notation "𝐃𝐩" => dualPorts 𝐩𝐬
local notation "𝐐" => Cat.idPorts r.program 𝐃𝐩
local notation "𝐏" => Cat.idPorts r.program 𝐩𝐬
/-- The identities of the sources of the sides. -/
local notation "𝐒" => Cat.idPorts r.program (Cat.ports r.program (cR.1 ++ cL.1))
local notation "𝐔" => Cat.cupPorts r.program 𝐃𝐩
/-- The sides of the node, as the expansion writes them. -/
local notation "𝐆𝐬" => CExpr.comp (.tensor (Cat.idPorts r.program (Cat.ports r.program cR.1))
    (Cat.sideE r.program 𝐃𝐩 true cL.1 cLt.2 xL))
  (.tensor (Cat.sideE r.program 𝐃𝐩 true cR.1 cRt.2 xR) (Cat.idPorts r.program (Cat.ports r.program cLt.2)))
local notation "𝐀" => CExpr.tensor 𝐒 𝐔
local notation "𝐁" => CExpr.tensor 𝐆𝐬 𝐏
local notation "𝐙" => CExpr.tensor (Cat.capPorts r.program 𝐩𝐬) (Cat.idPorts r.program (𝐫𝐬 ++ 𝐩𝐬))
local notation "𝐓" => Cat.rotMapE r.program 𝐱 𝐆𝐬 (Cat.ports r.program (cR.1 ++ cL.1)) 𝐩𝐬 𝐫𝐬
local notation "𝐪𝐬" => Section14Composite.leafPorts Cat r.program (Cat.pws r.program 𝐩𝐬)
local notation "𝐌₀" => rotMidDisc Cat r.program oR oL ss (rotPorts Cat r.program cJ.1) dJ
local notation "𝐌" => 𝐅 𝐌₀
local notation "𝐍" => (portLens 𝐖 (Cat.ports r.program cJ.1)).sum
local notation "𝐛" => rotPorts Cat r.program cJ.1
local notation "𝐘" => WordNode.dualWord (Cat.pws r.program 𝐩𝐬)
local notation "𝐩" => (⟨.pairing, Cat.capPorts r.program 𝐪𝐬, 𝐘 ++ Cat.pws r.program 𝐩𝐬, []⟩ : Section14Composite.Piece P)
local notation "𝐝₀" => rotDisc' Cat r.program oR oL ss cJ.1 cJ.2 dJ
local notation "𝐮" => inclPre oR ++ inclPre oL ++ seamInnerSteps ss 𝐛.length
local notation "𝐲" => inclPre oL ++ inclPre oR
local notation "𝐨𝐉" => o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐐
local notation "𝐄₀" => (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).1
local notation "𝐃" Gf:arg R':arg => CExpr.comp (𝐅 Gf) (.tensor (Cat.idPorts r.program [])
  (.tensor (Cat.capPorts r.program 𝐪𝐬) (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program R'))))


local notation "𝐉" => 𝐅 dJ

/-- The ambient expression of the port calculation is arbitrary and does not occur
in the result. A prefix of identities realizes any prescribed offset. -/
theorem posAt_in_context (c : CExpr P.R.signature) (o : ℕ) : ∃ t i v, PosAt t c o i v := by
  induction o generalizing c with
  | zero => exact ⟨_, _, _, .refl⟩
  | succ o ih =>
    obtain ⟨t,i,v,h⟩ := ih (.tensor (.identity (0, false)) c)
    exact ⟨_, _, _, h.tens_r⟩

theorem rotSides_widths {j : ℕ} (dJ : Disc Letter (Section14Composite.Piece P))
    (htr : ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF r.program L M = Cat.trW (Cat.pws r.program L) M)
    {iS : ℕ}
    (hR : SideSpec Cat r.program legS K iS 0 3 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
      (itemsWord r.program cR.1) (itemsWord r.program cRt.2) oR)
    (hL : SideSpec Cat r.program legS K iS 1 2 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
      (itemsWord r.program cL.1) (itemsWord r.program cLt.2) oL)
    (hwR : RotSideWires oR cR.1 cRt.2) (hwL : RotSideWires oL cL.1 cLt.2)
    (hne : 𝐃𝐩 ≠ [])
    (hRok : RotSideWordsOK Cat r.program 𝐃𝐩 (sideCurs oR))
    (hLok : RotSideWordsOK Cat r.program 𝐃𝐩 (sideCurs oL))
    (hTy : LetTyped P.X 𝐖 𝐓) (o : ℕ) :
    Occless 𝐆𝐬 ∧
      (runSrc 𝐖 𝐆𝐬 (o + leafCount 𝐀)).length = (runTgt 𝐖 𝐒 o).length + 𝐍 ∧
      (runTgt 𝐖 𝐆𝐬 (o + leafCount 𝐀)).length = 𝐍 + (runSrc 𝐖 𝐱 𝐨𝐉).length := by
  obtain ⟨ctx, it, vt, hp⟩ := posAt_in_context (P := P) 𝐓 o
  have hfacts := rotSides_portFacts (Cat := Cat) (ws := r.program) (cJ := cJ) (cR := cR) (cL := cL)
    (cLt := cLt) (cRt := cRt) (xJ := 𝐱) (xR := xR) (xL := xL)
    (oR := oR) (oL := oL) (X := P.X) (ss := []) (dJ := dJ) (oD := 0)
    (lm := id) (U := fun _ => False) htr hR hL hwR hwL hne hRok hLok hp hTy
    (fun _ _ _ _ _ hx => hx.elim)
  exact ⟨hfacts.1, hfacts.2.1, hfacts.2.2.1⟩

local notation "𝐥" => Record.discLeg Cat K r
local notation "𝐊𝐒" => rotDiscKeysS Cat r.program 𝐥 K (r.exprLegs K) seamCtrA seamCtrI
local notation "𝐤𝐩" => Record.keyPartsAt Cat K cands r 𝐊𝐒
local notation "𝐤𝐃" => Record.discKeys' Cat K cands r 𝐊𝐒 r.rootNode

/-- All three placement conclusions needed by the rotated node simulation.
The keys are read at one reference seat, which can differ from the current pairing. -/
theorem Record.rotMap_place_of_seat {i o tR tL j k m n : ℕ}
    (he : r.exprs[i]? = some (.rotMap tR tL j k)) (hj : j < i)
    (hs : Record.ReaderSeat Cat K r 𝐥 cands ext Δr 𝐤𝐃 𝐤𝐩 i o ∨ CExpr.varKinds (Record.xAt Cat K r i) = [])
    (hP : Record.partsAt' Cat 𝐥 cands K r i = discParts 𝐝₀)
    (hb : (Record.letterEs' Cat K r 𝐥 cands ext i o).2.1 =
      prefL [Step.tens_l] (Record.letterEs' Cat K r 𝐥 cands ext i o).1)
    (hx : Record.xAt Cat K r i = 𝐓)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvr : Δr.Valid 𝐊) (hdr : PartsDen Cat r.program (Δr.term 𝐊))
    (htr : ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF r.program L M = Cat.trW (Cat.pws r.program L) M)
    {iS : ℕ}
    (hR : SideSpec Cat r.program legS K iS 0 3 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
      (itemsWord r.program cR.1) (itemsWord r.program cRt.2) oR)
    (hL : SideSpec Cat r.program legS K iS 1 2 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
      (itemsWord r.program cL.1) (itemsWord r.program cLt.2) oL)
    (hwR : RotSideWires oR cR.1 cRt.2) (hwL : RotSideWires oL cL.1 cLt.2)
    (hne : 𝐃𝐩 ≠ [])
    (hRok : RotSideWordsOK Cat r.program 𝐃𝐩 (sideCurs oR))
    (hLok : RotSideWordsOK Cat r.program 𝐃𝐩 (sideCurs oL))
    (hTy : LetTyped P.X 𝐖 𝐓)
    (hseams : seamsOf Cat r.program 𝐥 cands i oR oL 𝐛 m n = some ss)
    (hss : SeamsShaped oR oL ss 𝐃𝐩.length)
    (hv : 𝐝₀.Valid 𝐊)
    (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, g b o rotOneTag [p,u,v] (o,p) = some (b+u,v))
    (hsub : ∀ e ∈ rotSidesEntries Cat r.program oR oL ss cJ cR cL cLt cRt o, e ∈ 𝐄₀)
    (htop : ∀ w, KeysAt 𝐤𝐃 w (𝐤𝐩 i).disc →
      RotTopLabels code 𝐌.varKinds yD w (nVars 𝐌 - nVars 𝐉)) :
    ∀ (path : List Step) (Gf : Disc Letter (Section14Composite.Piece P)) (R' : Word)
      (EG : List LetterEntry) (σ' : ℕ → ℕ) (iD vbD : ℕ) (lD : H),
      DiscInnerE 𝐊 isDiscL splitAtL cutAtL 𝐝₀ 𝐄₀ (.pairing Gf [] 𝐘 R' 𝐩) EG σ' →
      FamDiscAt Δr path (.pairing Gf [] 𝐘 R' 𝐩) → (∀ e ∈ EG, UnderE path e 𝐄) →
      PosAtL 𝐨 1 𝐜𝐃 (𝐃 Gf R') (compressedBase 𝐜𝐃 path 0) iD vbD lD →
      RotTopLabels code 𝐌.varKinds yD vbD (nVars 𝐌 - nVars 𝐉) ∧
      (∀ j' x, j' < 𝐍 → ((runSrc 𝐖 𝐆𝐬 (o + leafCount 𝐀)).map Prod.fst)[(runTgt 𝐖 𝐒 o).length + j']? = some x →
        U x → 𝐥𝐦 x = rotCupImage Cat r.program oR oL ss dJ cJ.1 cJ.2 (compressedBase 𝐜𝐃 path 0) j') ∧
      (∀ j' < 𝐍, ∀ x, ((runTgt 𝐖 𝐆𝐬 (o + leafCount 𝐀)).map Prod.fst)[j']? = some x → U x →
        𝐥𝐦 x = rotCupImage Cat r.program oR oL ss dJ cJ.1 cJ.2 (compressedBase 𝐜𝐃 path 0) j') := by
  intro path Gf R' EG σ' iD vbD lD h hf hLE hD
  have hread := rotSidesRead_sync (U := fun _ => True) (cR := cR) (cL := cL) (cLt := cLt) (cRt := cRt) (o := o)
    h hf hLE hv hext hap hg hne hss hsub
  obtain ⟨-, eG⟩ := rotNode_layer_eq Cat htr xR xL hR hL hwR hwL
  have hΔ : (Record.partsAt' Cat 𝐥 cands K r i).disc = some 𝐝₀ := by rw [hP]; rfl
  have hgood := Record.rotMap_discSeat he hj hs hP hb hx eG hne
  have hlabels := rotTopLabels_of_link (Cat := Cat) (K := K) (r := r) (cJ := cJ)
    (cR := cR) (cL := cL) (cLt := cLt) (cRt := cRt) (o := o) (oR := oR) (oL := oL)
    (ss := ss) (dJ := dJ) (c₂ := cJ.2) (code := code) (Δ := Δr)
    (kD := 𝐤𝐃) (envD := 𝐤𝐩) (y := yD) hΔ hact hone hσ hvr hdr hext hap hg hv hne hss hsub
    hRok hLok hseams hD.posAt hread hgood htop
  obtain ⟨ctx, it, vt, hp⟩ := posAt_in_context (P := P) 𝐓 o
  have hfacts := rotSides_portFacts (Cat := Cat) (ws := r.program) (cJ := cJ) (cR := cR) (cL := cL)
    (cLt := cLt) (cRt := cRt) (xJ := 𝐱) (xR := xR) (xL := xL)
    (oR := oR) (oL := oL) (X := P.X) (ss := ss) (dJ := dJ)
    (lm := 𝐥𝐦) (U := U) (oD := compressedBase 𝐜𝐃 path 0) htr hR hL hwR hwL hne hRok hLok hp hTy
    (fun e he x y hy _ => hread e he x y hy trivial)
  exact ⟨hlabels, hfacts.2.2.2⟩


end SymPlGH.Paper.Section14Record
