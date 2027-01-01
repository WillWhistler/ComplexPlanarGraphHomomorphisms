module

public import SymPlGH.Paper.Section14PlusDiscRotSidesAtG
public import SymPlGH.Paper.Section14PlusDiscRotSidesAdjActual
public import SymPlGH.Paper.Section14PlusDiscFamilyHeadSides
public import SymPlGH.Paper.Section14PlusDiscFamilyAdjNode

/-!
# The half of the sides and the seams at the actual disc (Section 14.10, Lemma 14.47)

At a node `.rotMap` whose disc `rotDisc′` has become, after the cups placed later strictly inside its front, the pairing
of an actual disc `Gf` (with the moved disc `FJ` of the map of the form inside it and the two adjoints around `FJ`
standing at the old leaf and variable bases), the half of the sides and the seams holds at the actual pairing
(`rotSidesHalf_sync`). The images of the letters of the sides are read at the original disc (`rotSidesRead_sync`); the
sources of the actual disc reach the readers of the inclusions at their original leaves (`rotSides_src_actual`); the
outputs of the adjoints stand at the original addresses (`rotAdjOuts_eq`) and are joined to the source places of `FJ`
with their moves (`rotAdj_bands`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

/-! ## The adjoints at the original addresses -/

section Addr

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)

theorem rotSides_rotPorts_of_ne {c₁ : List Item} (hne : dualPorts (Cat.ports ws c₁) ≠ []) :
    rotPorts Cat ws c₁ = dualPorts (Cat.ports ws c₁) := by
  unfold rotPorts
  split
  · rename_i h; exact absurd h hne
  · rfl

variable (oR oL : Option (RotSide P))

/-- The leaf base below the two adjoints does not depend on the disc inside them. -/
theorem compressedBase_adj (F F' : Disc Letter (Section14Composite.Piece P)) (o : ℕ) :
    compressedBase (𝐅 (adjL Cat oR oL (adjR Cat oR oL F))) (inclPre oL ++ inclPre oR) o =
      compressedBase (𝐅 (adjL Cat oR oL (adjR Cat oR oL F'))) (inclPre oL ++ inclPre oR) o := by
  cases oR <;> cases oL <;> simp only [adjL, adjR, inclPre, List.append_nil, List.nil_append, List.cons_append,
    Disc.term, Body.term, flatten, compressedBase, wireBaseV]

/-- The variable base below the two adjoints does not depend on the disc inside them. -/
theorem wireBaseV_adj (F F' : Disc Letter (Section14Composite.Piece P)) (v : ℕ) :
    wireBaseV (𝐅 (adjL Cat oR oL (adjR Cat oR oL F))) (inclPre oL ++ inclPre oR) v =
      wireBaseV (𝐅 (adjL Cat oR oL (adjR Cat oR oL F'))) (inclPre oL ++ inclPre oR) v := by
  cases oR <;> cases oL <;> simp only [adjL, adjR, inclPre, List.append_nil, List.nil_append, List.cons_append,
    Disc.term, Body.term, flatten, compressedBase, wireBaseV]

variable {Cat ws oR oL}

/-- **The images of the targets of the sides are the outputs of the adjoints**: read at the original disc standing at
the leaf `oD`, they are the outputs `rotAdjOuts` of the adjoints standing at their leaf in the part before the pairing. -/
theorem rotAdjOuts_eq {ss : List (Option (RotSide P) × Option (RotSide P))} {c₁ c₂ : List Item}
    {dJ : Disc Letter (Section14Composite.Piece P)} (hne : dualPorts (Cat.ports ws c₁) ≠ [])
    (hrA : ∀ r ∈ oR, RotAdjForm Cat ws r) (hsA : ∀ s ∈ oL, RotAdjForm Cat ws s) (oD : ℕ) :
    tgtWO (fun m => readTarget (𝐅 (rotDisc' Cat ws oR oL ss c₁ c₂ dJ)) oD
          (rotSideSIR oR oL ss (dualPorts (Cat.ports ws c₁)).length m))
        (dualPorts (Cat.ports ws c₁)).length (sideCurs oR) ++
      tgtWO (fun m => readTarget (𝐅 (rotDisc' Cat ws oR oL ss c₁ c₂ dJ)) oD
          (rotSideSIL oR oL ss (dualPorts (Cat.ports ws c₁)).length m))
        (dualPorts (Cat.ports ws c₁)).length (sideCurs oL) =
      rotAdjOuts oR oL (compressedBase (𝐅 (rotMidDisc Cat ws oR oL ss (rotPorts Cat ws c₁) dJ))
        (inclPre oR ++ inclPre oL ++ seamInnerSteps ss (rotPorts Cat ws c₁).length) oD) := by
  set n := (dualPorts (Cat.ports ws c₁)).length with hn
  have hn0 : n ≠ 0 := by rw [hn]; exact fun h => hne (List.length_eq_zero_iff.mp h)
  have hlen : (rotPorts Cat ws c₁).length = n := by rw [rotSides_rotPorts_of_ne Cat ws hne]
  have hsub : compressedSub (𝐅 (rotMidDisc Cat ws oR oL ss (rotPorts Cat ws c₁) dJ))
      (inclPre oR ++ inclPre oL ++ seamInnerSteps ss (rotPorts Cat ws c₁).length) =
      some (𝐅 (adjL Cat oR oL (adjR Cat oR oL dJ))) :=
    compressedSub_flatten (FamDiscAt.sub (rotSync_bottom Cat ws oR oL ss c₁ dJ).fam)
  set oA := compressedBase (𝐅 (rotMidDisc Cat ws oR oL ss (rotPorts Cat ws c₁) dJ))
    (inclPre oR ++ inclPre oL ++ seamInnerSteps ss (rotPorts Cat ws c₁).length) oD with hoA
  have hb : ∀ q : List Step, compressedBase (𝐅 (rotDisc' Cat ws oR oL ss c₁ c₂ dJ))
      (rotBottomPath oR oL ss n ++ q) oD = compressedBase (𝐅 (adjL Cat oR oL (adjR Cat oR oL dJ))) q oA := by
    intro q
    rw [hoA, ← compressedBase_append_at q hsub, hlen]
    simp only [rotBottomPath, List.cons_append, List.nil_append, List.append_assoc]
    rfl
  cases oR with
  | none =>
    cases oL with
    | none => rfl
    | some s =>
      have h6 := (hsA s rfl).leaves
      simp only [sideCurs, tgtWO, Option.map_none, Option.map_some, List.nil_append, rotSideSIL, hn0,
        if_false, Nat.lt_irrefl, readTarget, hb, rotAdjOuts]
      simp [rotSideColours, colourPair, Section14Composite.leafPorts, PlusCatalogue.idPorts, leafCount, adjL, adjR,
        Disc.term, Body.term, flatten, compressedBase]
  | some r =>
    have h6r := (hrA r rfl).leaves
    cases oL with
    | none =>
      simp only [sideCurs, tgtWO, Option.map_none, Option.map_some, List.append_nil, rotSideSIR, hn0,
        if_false, Nat.lt_irrefl, readTarget, inclPre, hb, rotAdjOuts]
      simp [rotSideColours, colourPair, Section14Composite.leafPorts, PlusCatalogue.idPorts, leafCount, adjL, adjR,
        sideTgt, Disc.term, Body.term, flatten, compressedBase]
    | some s =>
      have h6 := (hsA s rfl).leaves
      simp only [sideCurs, tgtWO, Option.map_some, List.singleton_append, rotSideSIR, rotSideSIL, hn0,
        if_false, Nat.lt_irrefl, readTarget, inclPre, rotAdjOuts]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hb, hb]
      simp [rotSideColours, colourPair, Section14Composite.leafPorts, PlusCatalogue.idPorts, leafCount, h6, adjL, adjR,
        sideTgt, Disc.term, Body.term, flatten, compressedBase]

variable {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit} {i ji ja : ℕ} {Yf uS uT : Word}

/-- **The wire of the source of a side read from its strings is listed**, when the catalogue spells every letter of the
kit in listed letters. -/
theorem sideSrc_listed (hwl : ∀ a, ∀ x ∈ Cat.wl a, x ∈ Cat.letters) {o : Option (RotSide P)}
    (h : SideSpec Cat ws leg K i ji ja Yf uS uT o) : Cat.Listed (sideSrc o) := by
  cases o with
  | none => intro x hx; simp [sideSrc] at hx
  | some sp =>
    obtain ⟨a, b, N, x, y, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
    exact hwl a

/-- **The wire of the target of a side read from its strings is listed**, when the catalogue spells every letter of the
kit in listed letters. -/
theorem sideTgt_listed (hwl : ∀ a, ∀ x ∈ Cat.wl a, x ∈ Cat.letters) {o : Option (RotSide P)}
    (h : SideSpec Cat ws leg K i ji ja Yf uS uT o) : Cat.Listed (sideTgt o) := by
  cases o with
  | none => intro x hx; simp [sideTgt] at hx
  | some sp =>
    obtain ⟨a, b, N, x, y, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
    exact hwl b

end Addr

/-! ## The half at the actual disc -/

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
local notation "𝐥𝐦" => Record.letterMapD' Cat K r leg cands ext g 𝐜𝐃
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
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
local notation "𝐄₀" => (Record.letterEs' Cat K r leg cands ext i o).1
local notation "𝐃" Gf:arg R':arg => CExpr.comp (𝐅 Gf) (.tensor (Cat.idPorts r.program [])
  (.tensor (Cat.capPorts r.program 𝐪𝐬) (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program R'))))

/-- **The half of the sides and the seams at the actual disc of a map of a rotated form.** The node facts: the sides
read from the strings (`SideSpec`, with their items `RotSideWires` and words `RotSideWordsOK`), the transport of the
catalogue along the ports (`htr`), the expansion typed by letters (`hTy`), the forms of the inclusions and of the
adjoints, the letters of the kit spelled in listed letters (`hwl`), and the shape of the seams. The text facts: the validity of the original disc, the
cover and apartness of the entries of the root, the one-letter reads (`hg`), and the entries of the sides among those
of the node. Then at every actual pairing of `Gf` in the disc of the root, with the moved disc `FJ` of the map of the
form, the two adjoints around it at their original bases, and the simulation of `x_J` by `FJ`, the half of the sides
and the seams holds. -/
theorem rotSidesHalf_sync {i o j : ℕ}
    (hact : ∀ t, act t 1 = 1)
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
    (hr : ∀ s ∈ oR, RotInclForm Cat r.program s) (hs : ∀ s ∈ oL, RotInclForm Cat r.program s)
    (hwl : ∀ a, ∀ x ∈ Cat.wl a, x ∈ Cat.letters)
    (hrA : ∀ s ∈ oR, RotAdjForm Cat r.program s) (hsA : ∀ s ∈ oL, RotAdjForm Cat r.program s)
    (hss : SeamsShaped oR oL ss 𝐃𝐩.length)
    (hv : 𝐝₀.Valid 𝐊)
    (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, g b o rotOneTag [p,u,v] (o,p) = some (b+u,v))
    (hsub : ∀ e ∈ rotSidesEntries Cat r.program oR oL ss cJ cR cL cLt cRt o, e ∈ 𝐄₀) :
    ∀ (path : List Step) (Gf : Disc Letter (Section14Composite.Piece P)) (R' : Word)
      (EG : List LetterEntry) (σ' : ℕ → ℕ) (iD vbD iT vbT : ℕ)
      (lT : H) (pF : List Step) (FJ : Disc Letter (Section14Composite.Piece P)) (τ : ℕ → ℕ) (iA : ℕ),
      DiscInnerE 𝐊 isDiscL splitAtL cutAtL 𝐝₀ 𝐄₀ (.pairing Gf [] 𝐘 R' 𝐩) EG σ' →
      FamDiscAt Δr path (.pairing Gf [] 𝐘 R' 𝐩) → (∀ e ∈ EG, UnderE path e 𝐄) →
      PosAtL 𝐨 1 𝐜𝐃 (𝐃 Gf R') (compressedBase 𝐜𝐃 path 0) iD vbD lT →
      PosAtL 𝐨 1 𝐜𝐓 𝐓 o iT vbT lT →
      FrontSync 𝐊 𝐌₀ (rotMidPath oR oL ss 𝐛) dJ 𝐍 Gf pF FJ → DiscInsAt 𝐊 dJ FJ τ →
      PosAtL 𝐨 1 𝐜𝐃 (𝐅 (adjL Cat oR oL (adjR Cat oR oL FJ))) (compressedBase 𝐌 𝐮 (compressedBase 𝐜𝐃 path 0)) iA
        (wireBaseV 𝐌 𝐮 vbD) (permLift (𝐨 𝐏) lT) →
      NodeSimS T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) 𝐥𝐦 U 𝐜𝐓 𝐜𝐃 yT yD τ 𝐱 (𝐅 FJ) 𝐨𝐉
        (compressedBase (𝐅 Gf) pF (compressedBase 𝐜𝐃 path 0)) (vbT + nVars 𝐀 + nVars 𝐁 + nVars 𝐐)
        (wireBaseV 𝐌 (rotMidPath oR oL ss 𝐛) vbD) (permLift (𝐨 𝐏) lT) (permLift (𝐨 𝐏) lT) →
      RotSidesHalf T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) 𝐥𝐦 U 𝐜𝐓 𝐜𝐃 yT yD 𝐒 𝐔 𝐆𝐬 𝐏 𝐐 𝐱 𝐏 𝐙 (𝐃 Gf R') o vbT
        (compressedBase 𝐜𝐃 path 0) vbD lT lT := by
  intro path Gf R' EG σ' iD vbD iT vbT lT pF FJ τ iA h hf hLE hD hT hsy _ hA hJ
  have hread := rotSidesRead_sync (U := U) (cR := cR) (cL := cL) (cLt := cLt) (cRt := cRt) (o := o)
    h hf hLE hv hext hap hg hne hss hsub
  obtain ⟨-, eG⟩ := rotNode_layer_eq Cat htr xR xL hR hL hwR hwL
  -- the bases of the moved disc of the map of the form
  set oD := compressedBase 𝐜𝐃 path 0 with hoD
  have hsubM : compressedSub 𝐌 𝐮 = some (𝐅 (adjL Cat oR oL (adjR Cat oR oL dJ))) :=
    compressedSub_flatten (FamDiscAt.sub (rotSync_bottom Cat r.program oR oL ss cJ.1 dJ).fam)
  have hpath : rotMidPath oR oL ss 𝐛 = 𝐮 ++ 𝐲 := by simp [rotMidPath, List.append_assoc]
  have hbase : compressedBase (𝐅 Gf) pF oD =
      compressedBase (𝐅 (adjL Cat oR oL (adjR Cat oR oL FJ))) 𝐲 (compressedBase 𝐌 𝐮 oD) := by
    rw [hsy.base, hpath, compressedBase_append_at _ hsubM, compressedBase_adj]
  have hbaseV : wireBaseV 𝐌 (rotMidPath oR oL ss 𝐛) vbD =
      wireBaseV (𝐅 (adjL Cat oR oL (adjR Cat oR oL FJ))) 𝐲 (wireBaseV 𝐌 𝐮 vbD) := by
    rw [hpath, wireBaseV_append _ hsubM, wireBaseV_adj]
  have hnil : 𝐨 (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program [])) = 1 :=
    rotOut_empty T P.X Cat r.program
  rw [eG] at hJ
  refine rotSidesHalf_atG hact (fun _ _ _ _ hp => hp) htr hR hL hwR hwL hne hRok hLok hT.posAt hTy _ _ _
    (fun x hx hu => rotSidesImg_read Cat r.program oR oL ss cJ cR cL cLt cRt o hread x hx hu)
    (rotSides_src_actual hact h hv hD hr hs (sideSrc_listed hwl hL) _) hJ ?_
  intro jj e z he hz
  have hq : rotQp Cat r.program cJ = 𝐃𝐩 := rfl
  rw [hq, rotAdjOuts_eq hne hrA hsA oD] at he
  rw [hbase] at hz
  rw [hbaseV]
  exact rotAdj_bands hact hnil hA hrA hsA (sideTgt_listed hwl hR)
    (sideTgt_listed hwl hL) jj e z he hz

end SymPlGH.Paper.Section14Record
