module

public import SymPlGH.Paper.Section14PlusDiscRotLayerReaders
public import SymPlGH.Paper.Section14PlusDiscReaderLight
public import SymPlGH.Paper.Section14PlusDiscFamilyVarTyped
public import SymPlGH.Paper.Section14PlusDiscFamilyVarText
public import SymPlGH.Paper.Section14PlusDiscFamilyVarSpecs
public import SymPlGH.Paper.Section14PlusDiscFamilyVarPorts
public import SymPlGH.Paper.Section14PlusDiscFamilyVarEntriesR
public import SymPlGH.Paper.Section14PlusDiscFamilySyncLink
public import SymPlGH.Paper.Section14PlusDiscNodeChildBend
public import SymPlGH.Paper.Section14PlusDiscC1Body
public import SymPlGH.Paper.Section14PlusDiscReaderRun
public import SymPlGH.Paper.Section14PlusDiscReaderSeatK
public import SymPlGH.Paper.Section14PlusDiscKeySeatRun
public import SymPlGH.Paper.Section14PlusDiscKeySeatConc

/-!
# The readers of the expansion of a map of a rotated form go to readers with the same keys (Section 14.10, Lemma 14.47)

At a node `.rotMap tR tL j k`, a place of its disc in the disc of the root carrying the keys of the disc of the node
gives, after the cups placed later, the actual disc (the pairing of an actual part `Gf`) standing from the same first
variable (`rotSeat_setup`). The readers of its expansion are those of the layer of the sides (the readers after the
transports of the currents of the sides past the ports, key `.trans i s u`) and those of the expansion of the map `j`:
the first go to the readers at the inclusions of the sides and of the seams (`rotLayer_reader`, `rotRead_key`), the
second to readers with the same keys by the invariant of `j`, at the place of the moved disc of `j` (`rotSync_link`),
whose variables carry the keys of the disc of `j`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

theorem KeysAt.drop_append {k A B : List PlusVarKey} {vb : ℕ} (h : KeysAt k vb (A ++ B)) :
    KeysAt k (vb + A.length) B := by
  intro m hm
  have := h (A.length + m) (by simp; omega)
  rw [List.getElem?_append_right (by omega), show A.length + m - A.length = m by omega] at this
  rw [Nat.add_assoc]; exact this

theorem KeysAt.take_append {k A B : List PlusVarKey} {vb : ℕ} (h : KeysAt k vb (A ++ B)) : KeysAt k vb A := by
  intro m hm
  have := h m (by simp; omega)
  rwa [List.getElem?_append_left hm] at this

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {Δr : Disc Letter (Section14Composite.Piece P)} {kD : List PlusVarKey}
  {envD : ℕ → KeyParts}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1

/-- **The actual disc at a seat of a node whose disc is a pairing**: after the cups placed later, the disc of the node
is, inside cups at the ends, a pairing of an actual part, standing in the disc of the root from the first variable of the
seat, with its insertion history and its entries under its place. -/
theorem rotSeat_setup {i o : ℕ} {Pth : List Step} {F G₀ : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ}
    {E' : List LetterEntry} {Y R : Word} {pp : Section14Composite.Piece P}
    (hΔ : (Record.partsAt' Cat leg cands K r i).disc = some (.pairing G₀ [] Y R pp))
    (hv : (Disc.pairing G₀ [] Y R pp).Valid 𝐊)
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E')
    (hDS : Record.DSliceDisc Cat r Δr kD envD i Pth F) :
    ∃ (Gf : Disc Letter (Section14Composite.Piece P)) (R' : Word) (EG : List LetterEntry) (τ : ℕ → ℕ)
      (path : List Step) (iD vbD : ℕ),
      DiscInnerE 𝐊 isDiscL splitAtL cutAtL (.pairing G₀ [] Y R pp) (Record.letterEs' Cat K r leg cands ext i o).1
        (.pairing Gf [] Y R' pp) EG τ ∧
      FamDiscAt Δr path (.pairing Gf [] Y R' pp) ∧ (∀ e ∈ EG, UnderE path e 𝐄) ∧
      PosAt 𝐜𝐃 (𝐅 (.pairing Gf [] Y R' pp)) (compressedBase 𝐜𝐃 path 0) iD vbD ∧ KeysAt kD vbD (envD i).disc := by
  obtain ⟨Δ, hΔ', hfam, hins, hEs⟩ := hlink
  rw [hΔ] at hΔ'
  cases hΔ'
  obtain ⟨G, EG, Wp, s, τ, hwr, hinner, -, hunder⟩ := DiscInsE.inner hins
  obtain ⟨Gf, R', Ea', rfl, -, -⟩ := DiscInnerE.pair (Ea := []) hv (by simp) hinner
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  obtain ⟨iF, vF, hpF⟩ := posAt_of_compressedSub hF
  have hkeys := hDS iF vF hpF
  obtain ⟨iG, hpG⟩ := hwr.posAt_inner _ _ _ hpF
  have hb : compressedBase 𝐜𝐃 (Pth ++ Wp) 0 = compressedBase (𝐅 F) Wp (compressedBase 𝐜𝐃 Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  refine ⟨Gf, R', EG, τ, Pth ++ Wp, iG, vF, hinner, hfam.trans' hwr.fam,
    fun e he => (hunder e he).trans hEs, ?_, hkeys⟩
  rw [hb]; exact hpG

section Layer

variable {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
  {c₂ : List Item} {cJ cR cL cLt cRt : List Item × List Item} {dJ Gf : Disc Letter (Section14Composite.Piece P)}
  {o : ℕ} {U : ℕ × ℕ → Prop} {σ : ℕ → ℕ} {path : List Step} {R' : Word}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop} {g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {E₀ E : List LetterEntry} {kT : List PlusVarKey}

local notation "𝐨𝐝" => compressedBase 𝐜𝐃 path 0
local notation "𝐥𝐦" => Record.letterMapD' Cat K r leg cands ext g 𝐜𝐃
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐩𝐬" => Cat.ports r.program cJ.1
local notation "𝐪𝐬" => Section14Composite.leafPorts Cat r.program (Cat.pws r.program 𝐩𝐬)
local notation "𝐘" => WordNode.dualWord (Cat.pws r.program 𝐩𝐬)
local notation "𝐩" => (⟨.pairing, Cat.capPorts r.program 𝐪𝐬, 𝐘 ++ Cat.pws r.program 𝐩𝐬, []⟩ : Section14Composite.Piece P)
local notation "𝐝" => Disc.pairing Gf [] 𝐘 R' 𝐩
local notation "𝐝₀" => rotDisc' Cat r.program oR oL ss cJ.1 c₂ dJ
local notation "𝐒" => rotSidesEntries Cat r.program oR oL ss cJ cR cL cLt cRt o
local notation "𝐃" => dualPorts 𝐩𝐬

/-- **The readers of the layer of the sides go to readers with the same keys**: at a place of the layer in the expansion
whose variables carry the keys of the layer, and a place of the actual disc whose variables carry the keys of the disc of
the node. -/
theorem rotLayer_goal {nd tR tL j k iD vbD vbB : ℕ} (hnd : r.exprs.getD nd (.cup 0) = .rotMap tR tL j k)
    (hleg : leg = Record.discLeg Cat K r)
    (h : DiscInnerE 𝐊 isDiscL splitAtL cutAtL 𝐝₀ E₀ 𝐝 E σ)
    (hf : FamDiscAt Δr path 𝐝) (hL : ∀ e ∈ E, UnderE path e 𝐄)
    (hv : 𝐝₀.Valid 𝐊)
    (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, g b o rotOneTag [p,u,v] (o,p) = some (b+u,v))
    (hn : 𝐃 ≠ []) (hss : SeamsShaped oR oL ss 𝐃.length)
    (hsub : ∀ e ∈ 𝐒, e ∈ E₀)
    (hR : SidePieceShape Cat K r nd 0 3 oR) (hLs : SidePieceShape Cat K r nd 1 2 oL)
    (hS : SeamsShape Cat K r nd oR oL ss) (hsl : ss.length + 1 = (rotPorts Cat r.program cJ.1).length)
    (hp : PosAt 𝐜𝐃 (𝐅 𝐝) 𝐨𝐝 iD vbD)
    {dk rest : List PlusVarKey}
    (hkD : KeysAt kD vbD (rotKeysS (Cat := Cat) (K := K) (r := r) nd 𝐩𝐬.length (rotPorts Cat r.program cJ.1).length
      oR oL dk))
    (hkT : KeysAt kT vbB (layerKeys nd 𝐃 (sideCurs oR) (sideCurs oL) ++ rest)) :
    ∀ x v, U x → (x, v) ∈ varLetters (layerE Cat r.program 𝐃 (sideCurs oR) (sideCurs oL)) vbB
      (rotSidesLeafB Cat r.program oR oL cJ o) →
      ∃ vD, (𝐥𝐦 x, vD) ∈ varLetters 𝐜𝐃 0 0 ∧ kD[vD]? = kT[v]? := by
  subst hleg
  intro x v hU hxv
  obtain ⟨s, u, hu, hs, hle, hkey, himg⟩ := layerE_readers Cat r.program
    (rotSidesPI oR oL ss 𝐃.length) nd hn (sideCurs oR) (sideCurs oL) (rotSideSIR oR oL ss 𝐃.length)
    (rotSideSIL oR oL ss 𝐃.length) _ vbB x v hxv
  have hside : (if s then oR else oL).isSome = true := by
    cases s <;> simpa [sideCurs] using hs
  have hx := isLetterOf_of_varLetters 𝐖 _ _ _ x v hxv
  have hsym : rotSidesSym Cat r.program oR oL ss cJ o x = rotSideSI oR oL ss 𝐃.length s u := by
    unfold rotSidesSym rotSidesImg
    rw [if_neg (by have := hx.1; omega)]
    have hq : rotQp Cat r.program cJ = 𝐃 := rfl
    simp only [hq]
    rw [himg]
    cases s <;> rfl
  have hmem := rotLayer_reader hnd h hf hL hv hext hap hg hn hss hsub hR hLs hS hsl hp hx hU s hu hside hsym
  have hk := rotRead_key (c₂ := c₂) (dJ := dJ) hnd hR hLs hS hsl hn s hu hside dk
  refine ⟨_, hmem, ?_⟩
  have hlt : wireBaseV (𝐅 𝐝₀) (rotSideSI oR oL ss 𝐃.length s u).1 0 <
      (rotKeysS (Cat := Cat) (K := K) (r := r) nd 𝐩𝐬.length (rotPorts Cat r.program cJ.1).length oR oL dk).length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hk; cases hk
  rw [hkD _ hlt, hk]
  have hlt' : v - vbB < (layerKeys nd 𝐃 (sideCurs oR) (sideCurs oL)).length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hkey; cases hkey
  have := hkT (v - vbB) (by simp; omega)
  rw [show vbB + (v - vbB) = v by omega, List.getElem?_append_left hlt', hkey] at this
  exact this.symm

end Layer

section Child

variable {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
  {c₁ c₂ : List Item} {dJ Gf : Disc Letter (Section14Composite.Piece P)}
  {σ : ℕ → ℕ} {path : List Step} {R' : Word} {E₀ E : List LetterEntry}

local notation "𝐨𝐝" => compressedBase 𝐜𝐃 path 0
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐩𝐬" => Cat.ports r.program c₁
local notation "𝐪𝐬" => Section14Composite.leafPorts Cat r.program (Cat.pws r.program 𝐩𝐬)
local notation "𝐘" => WordNode.dualWord (Cat.pws r.program 𝐩𝐬)
local notation "𝐩" => (⟨.pairing, Cat.capPorts r.program 𝐪𝐬, 𝐘 ++ Cat.pws r.program 𝐩𝐬, []⟩ : Section14Composite.Piece P)
local notation "𝐝" => Disc.pairing Gf [] 𝐘 R' 𝐩
local notation "𝐝₀" => rotDisc' Cat r.program oR oL ss c₁ c₂ dJ
local notation "𝐁" => rotPorts Cat r.program c₁

/-- **The moved disc of the map `j` inside the actual disc**: its place in the actual part before the pairing follows the
original place of the disc of `j` in the front, and it is linked to the node `j`. -/
theorem rotSync_link_free {j oJ : ℕ}
    (h : DiscInnerE 𝐊 isDiscL splitAtL cutAtL 𝐝₀ E₀ 𝐝 E σ)
    (hf : FamDiscAt Δr path 𝐝) (hL : ∀ e ∈ E, UnderE path e 𝐄)
    (hv : 𝐝₀.Valid 𝐊)
    (hj : (Record.partsAt' Cat leg cands K r j).disc = some dJ)
    (hsub : ∀ e ∈ prefL (rotInnerPath oR oL ss 𝐁.length) (Record.letterEs' Cat K r leg cands ext j oJ).1, e ∈ E₀) :
    ∃ p F τ Ea, FrontSync 𝐊 (rotMidDisc Cat r.program oR oL ss 𝐁 dJ) (rotMidPath oR oL ss 𝐁) dJ
        (portLens 𝐖 𝐩𝐬).sum Gf p F ∧
      Record.DLinkDisc Cat K r leg cands ext Δr j oJ (path ++ .compL :: p) F τ Ea := by
  have hpre : ∀ e ∈ prefL (rotMidPath oR oL ss 𝐁) (Record.letterEs' Cat K r leg cands ext j oJ).1,
      UnderE [.compL] e E₀ := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    apply underE_pref
    apply hsub
    exact List.mem_map.mpr ⟨e', he', by simp [rotMidPath, rotInnerPath]⟩
  obtain ⟨G', R'', E', hp', hD, hE⟩ := DiscInnerE.pair hv hpre h
  cases hp'
  have hn : 𝐘.length = (portLens 𝐖 𝐩𝐬).sum := by
    rw [portLens_sum]
    simp [WordNode.dualWord, PlusCatalogue.portsWord, PlusCatalogue.pws]
  rw [hn] at hD
  have hu : ∀ e ∈ (Record.letterEs' Cat K r leg cands ext j oJ).1,
      UnderE (rotMidPath oR oL ss 𝐁) e (prefL (rotMidPath oR oL ss 𝐁) (Record.letterEs' Cat K r leg cands ext j oJ).1) :=
    fun e he => underE_pref (List.mem_map.mpr ⟨e, he, rfl⟩)
  have h0 := frontMid_rotation Cat r.program oR oL ss dJ c₁
  obtain ⟨p, F, Ea, τ, hs, hi, he, -⟩ := DiscAfterE.project_sync hv.1 h0 hu (by omega) hD
  have hpf : FamDiscAt 𝐝 (.compL :: p) F := .pairing hs.seg.fam
  refine ⟨p, F, τ, Ea, hs, dJ, hj, hf.trans' hpf, hi.toInner.toE, ?_⟩
  intro e hem
  exact ((he e hem).trans hE).trans hL

/-- **The seat of the map of a rotated form at the actual disc gives a seat of its map `j`**: the moved disc of `j`
inside the actual disc, whose variables carry the keys of the disc of `j`. -/
theorem rotChild_seat {nd tR tL j k oJ iD vbD : ℕ}
    (hnd : r.exprs.getD nd (.cup 0) = .rotMap tR tL j k)
    (h : DiscInnerE 𝐊 isDiscL splitAtL cutAtL 𝐝₀ E₀ 𝐝 E σ)
    (hf : FamDiscAt Δr path 𝐝) (hL : ∀ e ∈ E, UnderE path e 𝐄)
    (hv : 𝐝₀.Valid 𝐊)
    (hp : PosAt 𝐜𝐃 (𝐅 𝐝) 𝐨𝐝 iD vbD)
    (hj : (Record.partsAt' Cat leg cands K r j).disc = some dJ)
    (hsub : ∀ e ∈ prefL (rotInnerPath oR oL ss 𝐁.length) (Record.letterEs' Cat K r leg cands ext j oJ).1, e ∈ E₀)
    (hR : SidePieceShape Cat K r nd 0 3 oR) (hLs : SidePieceShape Cat K r nd 1 2 oL)
    (hS : SeamsShape Cat K r nd oR oL ss) (hsl : ss.length + 1 = 𝐁.length) (hn : 0 < 𝐩𝐬.length)
    (hkD : KeysAt kD vbD (rotKeysS (Cat := Cat) (K := K) (r := r) nd 𝐩𝐬.length 𝐁.length oR oL (envD j).disc)) :
    ∃ Pth F σ' E', Record.DLinkDisc Cat K r leg cands ext Δr j oJ Pth F σ' E' ∧
      Record.DSliceDisc Cat r Δr kD envD j Pth F := by
  obtain ⟨p, F, τ, Ea, hs, hlink⟩ := rotSync_link_free h hf hL hv hj hsub
  refine ⟨_, F, τ, Ea, hlink, fun iD' vbD' hpos' => ?_⟩
  have hsubF : compressedSub (𝐅 𝐝) (.compL :: p) = some (𝐅 F) :=
    compressedSub_flatten (FamDiscAt.sub (FamDiscAt.pairing hs.seg.fam))
  obtain ⟨i', hposF⟩ := posAt_path _ _ _ _ _ _ hp hsubF
  have hb : compressedBase 𝐜𝐃 (path ++ .compL :: p) 0 = compressedBase (𝐅 𝐝) (.compL :: p) 𝐨𝐝 :=
    compressedBase_append_of _ _ _ _ _ (famDiscAt_compressedSub (Cat := Cat) (r := r) hf)
  rw [hb] at hpos'
  have he := hpos'.vb_eq_of_leaf hposF rfl
  subst he
  have hV : wireBaseV (𝐅 𝐝) (.compL :: p) vbD =
      wireBaseV (𝐅 (rotMidDisc Cat r.program oR oL ss 𝐁 dJ)) (rotMidPath oR oL ss 𝐁) vbD := hs.baseV vbD
  obtain ⟨pre, hpre, hlen⟩ := rotKeysS_pre hnd hR hLs hS hn hsl (envD j).disc
  rw [hpre] at hkD
  have := hkD.drop_append
  rw [hV, wb_rotMid Cat r.program oR oL ss 𝐁 dJ hsl]
  rw [hlen] at this
  simpa only [Nat.add_assoc] using this

end Child


section Step

variable {g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {U : ℕ × ℕ → Prop} {kT : List PlusVarKey} {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ}

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐥" => Record.discLeg Cat K r
local notation "𝐊𝐒" => rotDiscKeysS Cat r.program 𝐥 K (r.exprLegs K) seamCtrA seamCtrI
local notation "𝐤𝐩" => Record.keyPartsAt Cat K cands r 𝐊𝐒
local notation "𝐞" => Record.rotExtLetterEs Cat K r 𝐥 cands (rotSidesEntries Cat r.program)
  (Record.rotateLetterEs Cat K r) (Record.closeLetterEs Cat K r) (Record.detachedLetterEs Cat K r 𝐥 cands)
local notation "𝐄𝐫" => (Record.letterEs' Cat K r 𝐥 cands 𝐞 r.rootNode 0).1
local notation "𝐑" => Record.ReaderInv Cat K r 𝐥 cands 𝐞 g U Δr kT kD (Record.envTR Cat K r) 𝐤𝐩
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

theorem sitsAt_of_posAt_reader {D c : CExpr P.R.signature} {o i vb : ℕ} (h : PosAt D c o i vb) :
    SitsAt Cat r.program D c o := by
  induction h with
  | refl => exact subAt_self _
  | compL _ ih => exact ih.comp_left
  | compR _ ih => exact ih.comp_right
  | tens_l _ ih => exact ih.tensor_left
  | tens_r _ ih => exact ih.tensor_right

theorem varLetters_idPorts_reader (l : List (ℕ × Bool)) (vb o : ℕ) :
    varLetters (Cat.idPorts r.program l) vb o = [] := varLetters_eq_nil_of_varKinds (varKinds_idPorts Cat r.program l) vb o

theorem varLetters_cupPorts_reader (l : List (ℕ × Bool)) (vb o : ℕ) :
    varLetters (Cat.cupPorts r.program l) vb o = [] :=
  varLetters_eq_nil_of_varKinds (varKinds_cupPorts Cat r.program l) vb o

theorem varLetters_capPorts_reader (l : List (ℕ × Bool)) (vb o : ℕ) :
    varLetters (Cat.capPorts r.program l) vb o = [] :=
  varLetters_eq_nil_of_varKinds (varKinds_capPorts Cat r.program l) vb o

/-- **The readers of the expansion of a map of a rotated form**: those of its sides and those of its map. -/
theorem rotMapE_readers {xJ G : CExpr P.R.signature} {Lw Pp Rest : List (ℕ × Bool)} {vb o : ℕ} {x : ℕ × ℕ} {v : ℕ}
    (h : (x, v) ∈ varLetters (Cat.rotMapE r.program xJ G Lw Pp Rest) vb o) :
    (x, v) ∈ varLetters G vb (o + leafCount (CExpr.tensor (Cat.idPorts r.program Lw)
      (Cat.cupPorts r.program (dualPorts Pp)))) ∨
    (x, v) ∈ varLetters xJ (vb + nVars G) (o + leafCount (CExpr.tensor (Cat.idPorts r.program Lw)
      (Cat.cupPorts r.program (dualPorts Pp))) + leafCount (CExpr.tensor G (Cat.idPorts r.program Pp)) +
      leafCount (Cat.idPorts r.program (dualPorts Pp))) := by
  have n1 : ∀ l, nVars (Cat.idPorts r.program l) = 0 := fun l => nVars_eq_zero_of_varKinds (varKinds_idPorts Cat r.program l)
  have n2 : ∀ l, nVars (Cat.cupPorts r.program l) = 0 :=
    fun l => nVars_eq_zero_of_varKinds (varKinds_cupPorts Cat r.program l)
  simp only [PlusCatalogue.rotMapE, varLetters, List.mem_append, varLetters_idPorts_reader,
    varLetters_cupPorts_reader, varLetters_capPorts_reader, List.not_mem_nil, false_or, or_false] at h
  rcases h with h | h
  · left
    simpa [nVars, CExpr.varKinds, varKinds_idPorts, varKinds_cupPorts] using h
  · right
    have e1 : nVars (CExpr.tensor (Cat.idPorts r.program Lw) (Cat.cupPorts r.program (dualPorts Pp))) = 0 := by
      simp [nVars, CExpr.varKinds, varKinds_idPorts, varKinds_cupPorts]
    have e2 : nVars (CExpr.tensor G (Cat.idPorts r.program Pp)) = nVars G := by
      simp [nVars, CExpr.varKinds, varKinds_idPorts]
    rw [e1, e2, n1, Nat.add_zero, Nat.add_zero] at h
    exact h

/-- **The step of the readers at a map of a rotated form** (`.rotMap tR tL j k`): from the invariants of the earlier
nodes, the invariant of the node. -/
theorem Record.readerStep_rotMap
    (HD : ValueHyps Cat dimE K wk m₀ 𝐥 r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hlin : r.ExprsLinear) (hshape : ExprsTgtShape r.exprs)
    (hnil : ∀ p < r.program.length, r.program.word p ≠ [])
    (htrans : ∀ W w, ∃ x y, (K.transport W w true).src = x :: W ∧ (K.transport W w true).tgt = W ++ [y])
    (htr : ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF r.program L M = Cat.trW (Cat.pws r.program L) M)
    (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄𝐫.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, g b o rotOneTag [p,u,v] (o,p) = some (b+u,v)) :
    ∀ i o tR tL j k, r.exprs[i]? = some (.rotMap tR tL j k) → (∀ a, a < i → ∀ o', 𝐑 a o') → 𝐑 i o := by
  intro i o tR tL j k he ih
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hP := partsAt'_eq_env Cat 𝐥 cands K r i hi
  rw [he', nodePartsWith_rotMap] at hP
  split at hP
  swap
  · exact Record.readerInv_of_none hP
  rename_i Δ hd
  cases hc : r.plusAt Cat (rleg) K i with
  | none => exact Record.readerInv_of_plusAt_none hc
  | some c =>
  have hxi : Record.xAt Cat K r i = c := Record.xAt_of_plusAt hc
  refine Record.readerInv_of_goal fun iT vbT hT hTS hs => ?_
  have hw : WrapNodeAt Cat K r i o := ⟨c, hc, sitsAt_of_posAt_reader (hxi ▸ hT)⟩
  obtain ⟨hj, -⟩ := Record.childAt Cat K r hw he WrapChild.rotMap
  obtain ⟨dJ,lR,lL,lJ,cJ,cR,cL,cLt,cRt,oR,oL,ss,hΔj,hR,hL,hJ,hcJ,hcR,hcL,hcLt,hcRt,hppR,hppL,hseams,rfl⟩ :=
    rotMapDisc'_eq_some' Cat r.program 𝐥 cands hd
  simp only [Record.envParts', ite_eq_left hj] at hΔj
  obtain ⟨hne, -, hnodes⟩ := Record.rotMap_ports HD hlin hshape hnil he hJ hcJ
  obtain ⟨xR, xL, hx⟩ := Record.xAt_rotMap hw he hR hL hJ hcJ hcR hcL hcLt hcRt hnodes
  obtain ⟨hRs, hLs, hwR, hwL, -, -, -, -⟩ :=
    Record.rotMap_specs he hR hL hJ hcJ hcR hcL hcLt hcRt hppR hppL HD.rots hnil htrans
  have hss := seamsShaped_of_seamsOf Cat cands hseams hne
  obtain ⟨hv, -, -⟩ := Record.rotMap_node_letters (cJ := cJ) (cR := cR) (cL := cL)
    (cLt := cLt) (cRt := cRt) (xR := xR) (xL := xL) (oR := oR) (oL := oL) (ss := ss)
    (RT := P.R) (H := Unit) ⟨fun _ => 1, fun a => P.R.letterDim a, fun _ a => a, fun _ _ => rfl⟩ HD hnc hrot hS hw he hP hΔj hx
  obtain ⟨hsub, -, hpre⟩ := Record.rotMap_entry_groups (xR := xR) (xL := xL)
    he hj hR hL hJ hcJ hcR hcL hcLt hcRt hppR hppL hseams hx o
  have hb := Record.letterEs'_body_c1 Cat K r 𝐥 cands i o _ hP
  have hΔ : (Record.partsAt' Cat 𝐥 cands K r i).disc = some (rotDisc' Cat r.program oR oL ss cJ.1 cJ.2 dJ) := by
    rw [hP]; rfl
  have hRsh := sidePieceShape_of_spec hRs
  have hLsh := sidePieceShape_of_spec hLs
  have hSsh := seamsShape_of_seamsOf hseams
  have hrp : (rotPorts Cat r.program cJ.1).length = (dualPorts (Cat.ports r.program cJ.1)).length := by
    rw [rotPorts_eq_of_ne Cat r.program hne]
  have hsl : ss.length + 1 = (rotPorts Cat r.program cJ.1).length := by
    have h1 := (seamsOf_specS 1 _ hseams).1
    have h2 : 0 < (dualPorts (Cat.ports r.program cJ.1)).length := List.length_pos_of_ne_nil hne
    omega
  have hnpos : 0 < (Cat.ports r.program cJ.1).length := by
    have h2 : 0 < (dualPorts (Cat.ports r.program cJ.1)).length := List.length_pos_of_ne_nil hne
    simpa [dualPorts] using h2
  have hinode : r.exprs.getD i (.cup 0) = .rotMap tR tL j k := by
    rw [List.getD_eq_getElem _ _ hi, he']
  -- the keys of the node
  have hkp := Record.keyPartsAt_rotMap Cat K cands he hj
  have hKS : 𝐊𝐒 i tR tL j k (𝐤𝐩 j).disc = rotKeysS (Cat := Cat) (K := K) (r := r) i
      (Cat.ports r.program cJ.1).length (rotPorts Cat r.program cJ.1).length oR oL (𝐤𝐩 j).disc := by
    simp only [rotDiscKeysS, hR, hL, hJ, hcJ, hcR, hcL, hcLt, hcRt, hnodes, ↓reduceIte, hppR, hppL, rotKeysS]
  have hkdisc : (𝐤𝐩 i).disc = rotKeysS (Cat := Cat) (K := K) (r := r) i (Cat.ports r.program cJ.1).length
      (rotPorts Cat r.program cJ.1).length oR oL (𝐤𝐩 j).disc := by
    rw [hkp]; exact hKS
  have hkbody : (𝐤𝐩 i).body = (𝐤𝐩 i).disc := by rw [hkp]; rfl
  obtain ⟨env, henv, hkey⟩ := Record.envTR_node (Cat := Cat) (K := K) (r := r) hi
  rw [he'] at hkey
  have hkT : Record.envTR Cat K r i =
      layerKeys i (dualPorts (Cat.ports r.program cJ.1)) (sideCurs oR) (sideCurs oL) ++ Record.envTR Cat K r j := by
    rw [hkey]
    show rotTextKeys Cat r.program (r.exprLegs K) i tR tL j k env = _
    rw [rotTextKeys_eq_layer htr hR hL hJ hcJ hcR hcL hcLt hcRt hnodes hRs hLs hwR hwL, henv j hj]
  obtain ⟨hsrc, hlay⟩ := rotNode_layer_eq Cat (c₁ := cJ.1) htr xR xL hRs hLs hwR hwL
  -- a seat of the disc of the node
  have hseat : ∃ Pth F σ E', Record.DLinkDisc Cat K r 𝐥 cands 𝐞 Δr i o Pth F σ E' ∧
      Record.DSliceDisc Cat r Δr kD 𝐤𝐩 i Pth F := by
    rcases hs with h1 | ⟨Pth, Bi, Bp, σ, E', hl, hd'⟩ | ⟨Pth, t, ⟨ht, -⟩, -⟩
    · exact h1
    · obtain ⟨F, E'', rfl, hF⟩ := Record.hconv_discParts hP hb Pth _ Bp σ E' hl
      refine ⟨_, F, σ, E'', hF, fun iD vbD hpos => ?_⟩
      have hsub' := Record.dLinkBody_sub hl
      obtain ⟨iB, vB, hpB⟩ := posAt_of_compressedSub hsub'
      have hk := hd' iB vB hpB
      have hbase : compressedBase 𝐜𝐃 (Pth ++ [Step.tens_l]) 0 = compressedBase 𝐜𝐃 Pth 0 := by
        rw [compressedBase_append_of _ _ _ _ _ hsub']
        simp [Body.append, Body.term, flatten, compressedBase]
      have hvb := hpos.vb_eq_of_leaf hpB hbase
      subst hvb
      rw [← hkbody]; exact hk
    · rw [hP] at ht; cases ht
  obtain ⟨Pth, F, σ, E', hlink, hDS⟩ := hseat
  obtain ⟨Gf, R', EG, τ, path, iD, vbD, hin, hf, hL', hp, hkeys⟩ := rotSeat_setup hΔ hv hlink hDS
  rw [hkdisc] at hkeys
  intro x v hU hxv
  rw [hx] at hxv
  rcases rotMapE_readers hxv with h1 | h1
  · rw [hlay, hsrc] at h1
    exact rotLayer_goal hinode rfl hin hf hL' hv hext hap hg hne hss (hsub) hRsh hLsh hSsh hsl hp hkeys
      (kT := kT) (vbB := vbT) (rest := Record.envTR Cat K r j) (by rw [← hkT]; exact hTS) x v hU h1
  · have hrel := (PosAt.refl (c := Cat.rotMapE r.program (Record.xAt Cat K r j)
      (CExpr.comp (.tensor (Cat.idPorts r.program (Cat.ports r.program cR.1))
        (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1)) true cL.1 cLt.2 xL))
        (.tensor (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1)) true cR.1 cRt.2 xR)
          (Cat.idPorts r.program (Cat.ports r.program cLt.2))))
      (Cat.ports r.program (cR.1 ++ cL.1)) (Cat.ports r.program cJ.1) (Cat.ports r.program cJ.2))).compR.compR.compL.tens_r.tens_l
    rw [← hx] at hrel
    have hnG : nVars (CExpr.comp (.tensor (Cat.idPorts r.program (Cat.ports r.program cR.1))
        (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1)) true cL.1 cLt.2 xL))
        (.tensor (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1)) true cR.1 cRt.2 xR)
          (Cat.idPorts r.program (Cat.ports r.program cLt.2)))) =
        (layerKeys i (dualPorts (Cat.ports r.program cJ.1)) (sideCurs oR) (sideCurs oL)).length := by
      rw [hlay]; exact varKinds_length_layerE Cat r.program i _ _ _
    refine (Record.readerGoal_of_child hT hTS hrel ?_ (ih j hj _) ?_) x v hU ?_
    · rw [hkT]
      have := keysAt_append_right (layerKeys i (dualPorts (Cat.ports r.program cJ.1)) (sideCurs oR) (sideCurs oL))
        (Record.envTR Cat K r j)
      convert this using 1
      simp only [nVars, CExpr.varKinds, varKinds_idPorts, varKinds_cupPorts, List.length_append, List.length_nil]
      simp only [nVars, CExpr.varKinds, varKinds_idPorts, List.length_append, List.length_nil] at hnG
      omega
    · refine Or.inl (Or.inl ?_)
      refine (rotChild_seat hinode hin hf hL' hv hp hΔj ?_ hRsh hLsh hSsh
        hsl hnpos hkeys)
      simpa only [Nat.zero_add, Nat.add_assoc] using hpre
    · convert h1 using 2
      · simp only [nVars, CExpr.varKinds, varKinds_idPorts, varKinds_cupPorts, List.length_append, List.length_nil]
        omega
      · simp only [leafCount]; omega

theorem nVars_rotMapE_reader (xJ G : CExpr P.R.signature) (Lw Pp Rest : List (ℕ × Bool)) :
    nVars (Cat.rotMapE r.program xJ G Lw Pp Rest) = nVars G + nVars xJ := by
  simp only [PlusCatalogue.rotMapE, nVars, CExpr.varKinds, varKinds_idPorts, varKinds_cupPorts, varKinds_capPorts,
    List.length_append, List.length_nil]
  omega

/-- **The keys of the expansion pass from a map of a rotated form to its map**: the place of the expansion of the map
`j` inside that of the node carries the keys of `j`, after the keys of the sides. -/
theorem Record.tPart_rotMap {i o tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k))
    (hc0 : ∃ c, r.plusAt Cat (rleg) K i = some c) (hT : Record.TPart Cat K r i o) :
    Record.TPart Cat K r j
      (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨c, hc⟩ := hc0
  have hxi : Record.xAt Cat K r i = c := Record.xAt_of_plusAt hc
  have hc' := hc
  rw [plusAt_eq _ _ _ _ _ hi, he'] at hc'
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
  obtain ⟨xR, -, xL, -, xJ, hxJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hcL, cLt, hcLt, cRt, hcRt, rfl⟩ := hc'
  have hj : j < i := by
    by_contra hj; simp [hj] at hxJ
  simp only [hj, ite_true] at hxJ
  have hxj : Record.xAt Cat K r j = xJ := Record.xAt_of_plusAt hxJ
  obtain ⟨env, henv, hkey⟩ := Record.envTR_node (Cat := Cat) (K := K) (r := r) hi
  rw [he'] at hkey
  have hkT : Record.envTR Cat K r i =
      (sideKeys Cat r.program i false (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) cL.1
        cLt.2 (env tL) ++
       sideKeys Cat r.program i true (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) cR.1
        cRt.2 (env tR)) ++ Record.envTR Cat K r j := by
    rw [hkey]
    show rotTextKeys Cat r.program (r.exprLegs K) i tR tL j k env = _
    simp only [rotTextKeys, hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, henv j hj]
  have hci := Record.envTR_count (Cat := Cat) (K := K) (r := r) hc
  have hcj := Record.envTR_count (Cat := Cat) (K := K) (r := r) hxJ
  rw [hkT, List.length_append, hcj] at hci
  have h0 := (PosAt.refl (c := Record.xAt Cat K r i))
  rw [hxi] at h0
  have hrel := h0.compR.compR.compL.tens_r.tens_l
  rw [← hxi, ← hxj] at hrel
  refine hT.child hrel ?_ ?_
  · have := keysAt_append_right
      (sideKeys Cat r.program i false (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) cL.1
        cLt.2 (env tL) ++
       sideKeys Cat r.program i true (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) cR.1
        cRt.2 (env tR)) (Record.envTR Cat K r j)
    rw [hkT]
    convert this using 1
    simp only [nVars, CExpr.varKinds, varKinds_idPorts, varKinds_cupPorts, varKinds_capPorts, List.length_append,
      List.length_nil] at hci ⊢
    omega
  · rw [Record.childOff, hxi]
    simp [PlusCatalogue.rotMapE, compressedBase, Nat.add_assoc]

/-- **The seat of a map of a rotated form passes to its map** (the seats `Record.SeatK` of the seated root): a seat of
the disc of the node (or no variables) gives one of the moved disc of its map `j`, whose variables carry the keys of the
disc of `j`; and the place of the expansion of `j` inside that of the node carries the keys of `j`, after the keys of
the layer of the sides. -/
theorem Record.seatK_rotMap
    (HD : ValueHyps Cat dimE K wk m₀ 𝐥 r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hlin : r.ExprsLinear) (hshape : ExprsTgtShape r.exprs)
    (hnil : ∀ p < r.program.length, r.program.word p ≠ [])
    (htrans : ∀ W w, ∃ x y, (K.transport W w true).src = x :: W ∧ (K.transport W w true).tgt = W ++ [y])
    (htr : ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF r.program L M = Cat.trW (Cat.pws r.program L) M) :
    ∀ i o tR tL a k, r.exprs[i]? = some (.rotMap tR tL a k) → (∃ c, r.plusAt Cat (rleg) K i = some c) →
      Record.SeatK Cat K r cands (Record.extC Cat K cands r) Δr kD 𝐊𝐒 i o →
      Record.SeatK Cat K r cands (Record.extC Cat K cands r) Δr kD 𝐊𝐒 a
        (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o) := by
  intro i o tR tL j k he hc0 ⟨hsV, hTP⟩
  have hT' := Record.tPart_rotMap he hc0 hTP
  refine ⟨?_, hT'⟩
  rcases hsV with hs | hz
  swap
  · exact Or.inr (Record.noVars_wrapChild he WrapChild.rotMap hc0 hz)
  refine Or.inl (Or.inl ?_)
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨c, hc⟩ := hc0
  have hxi : Record.xAt Cat K r i = c := Record.xAt_of_plusAt hc
  obtain ⟨iT, vbT, hT, -⟩ := hTP
  have hw : WrapNodeAt Cat K r i o := ⟨c, hc, sitsAt_of_posAt_reader (hxi ▸ hT)⟩
  obtain ⟨hj, -⟩ := Record.childAt Cat K r hw he WrapChild.rotMap
  have hP := partsAt'_eq_env Cat 𝐥 cands K r i hi
  rw [he', nodePartsWith_rotMap] at hP
  split at hP
  swap
  · exfalso
    rcases hs with ⟨_, _, _, _, ⟨Δ, hΔ, -⟩, -⟩ | ⟨_, _, _, _, _, ⟨b, hb, -⟩, -⟩ | ⟨_, _, ⟨ht, -⟩, -⟩
    · rw [hP] at hΔ; cases hΔ
    · rw [hP] at hb; cases hb
    · rw [hP] at ht; cases ht
  rename_i Δ hd
  obtain ⟨dJ,lR,lL,lJ,cJ,cR,cL,cLt,cRt,oR,oL,ss,hΔj,hR,hL,hJ,hcJ,hcR,hcL,hcLt,hcRt,hppR,hppL,hseams,rfl⟩ :=
    rotMapDisc'_eq_some' Cat r.program 𝐥 cands hd
  simp only [Record.envParts', ite_eq_left hj] at hΔj
  obtain ⟨hne, -, hnodes⟩ := Record.rotMap_ports HD hlin hshape hnil he hJ hcJ
  obtain ⟨xR, xL, hx⟩ := Record.xAt_rotMap hw he hR hL hJ hcJ hcR hcL hcLt hcRt hnodes
  obtain ⟨hRs, hLs, -, -, -, -, -, -⟩ :=
    Record.rotMap_specs he hR hL hJ hcJ hcR hcL hcLt hcRt hppR hppL HD.rots hnil htrans
  obtain ⟨hv, -, -⟩ := Record.rotMap_node_letters (cJ := cJ) (cR := cR) (cL := cL)
    (cLt := cLt) (cRt := cRt) (xR := xR) (xL := xL) (oR := oR) (oL := oL) (ss := ss)
    (RT := P.R) (H := Unit) ⟨fun _ => 1, fun a => P.R.letterDim a, fun _ a => a, fun _ _ => rfl⟩ HD hnc hrot hS hw he
    hP hΔj hx
  obtain ⟨-, -, hpre⟩ := Record.rotMap_entry_groups (xR := xR) (xL := xL)
    he hj hR hL hJ hcJ hcR hcL hcLt hcRt hppR hppL hseams hx o
  have hb := Record.letterEs'_body_c1 Cat K r 𝐥 cands i o _ hP
  have hΔ : (Record.partsAt' Cat 𝐥 cands K r i).disc = some (rotDisc' Cat r.program oR oL ss cJ.1 cJ.2 dJ) := by
    rw [hP]; rfl
  have hRsh := sidePieceShape_of_spec hRs
  have hLsh := sidePieceShape_of_spec hLs
  have hSsh := seamsShape_of_seamsOf hseams
  have hsl : ss.length + 1 = (rotPorts Cat r.program cJ.1).length := by
    have h1 := (seamsOf_specS 1 _ hseams).1
    have h2 : 0 < (dualPorts (Cat.ports r.program cJ.1)).length := List.length_pos_of_ne_nil hne
    have hrp : (rotPorts Cat r.program cJ.1).length = (dualPorts (Cat.ports r.program cJ.1)).length := by
      rw [rotPorts_eq_of_ne Cat r.program hne]
    omega
  have hnpos : 0 < (Cat.ports r.program cJ.1).length := by
    have h2 : 0 < (dualPorts (Cat.ports r.program cJ.1)).length := List.length_pos_of_ne_nil hne
    simpa [dualPorts] using h2
  have hinode : r.exprs.getD i (.cup 0) = .rotMap tR tL j k := by
    rw [List.getD_eq_getElem _ _ hi, he']
  have hkp := Record.keyPartsAt_rotMap Cat K cands he hj
  have hKS : 𝐊𝐒 i tR tL j k (𝐤𝐩 j).disc = rotKeysS (Cat := Cat) (K := K) (r := r) i
      (Cat.ports r.program cJ.1).length (rotPorts Cat r.program cJ.1).length oR oL (𝐤𝐩 j).disc := by
    simp only [rotDiscKeysS, hR, hL, hJ, hcJ, hcR, hcL, hcLt, hcRt, hnodes, ↓reduceIte, hppR, hppL, rotKeysS]
  have hkdisc : (𝐤𝐩 i).disc = rotKeysS (Cat := Cat) (K := K) (r := r) i (Cat.ports r.program cJ.1).length
      (rotPorts Cat r.program cJ.1).length oR oL (𝐤𝐩 j).disc := by
    rw [hkp]; exact hKS
  have hkbody : (𝐤𝐩 i).body = (𝐤𝐩 i).disc := by rw [hkp]; rfl
  have hseat : ∃ Pth F σ E', Record.DLinkDisc Cat K r 𝐥 cands 𝐞 Δr i o Pth F σ E' ∧
      Record.DSliceDisc Cat r Δr kD 𝐤𝐩 i Pth F := by
    rcases hs with h1 | ⟨Pth, Bi, Bp, σ, E', hl, hd'⟩ | ⟨Pth, t, ⟨ht, -⟩, -⟩
    · exact h1
    · obtain ⟨F, E'', rfl, hF⟩ := Record.hconv_discParts hP hb Pth _ Bp σ E' hl
      refine ⟨_, F, σ, E'', hF, fun iD vbD hpos => ?_⟩
      have hsub' := Record.dLinkBody_sub hl
      obtain ⟨iB, vB, hpB⟩ := posAt_of_compressedSub hsub'
      have hk := hd' iB vB hpB
      have hbase : compressedBase 𝐜𝐃 (Pth ++ [Step.tens_l]) 0 = compressedBase 𝐜𝐃 Pth 0 := by
        rw [compressedBase_append_of _ _ _ _ _ hsub']
        simp [Body.append, Body.term, flatten, compressedBase]
      have hvb := hpos.vb_eq_of_leaf hpB hbase
      subst hvb
      rw [← hkbody]; exact hk
    · rw [hP] at ht; cases ht
  obtain ⟨Pth, F, σ, E', hlink, hDS⟩ := hseat
  obtain ⟨Gf, R', EG, τ, path, iD, vbD, hin, hf, hL', hp, hkeys⟩ := rotSeat_setup hΔ hv hlink hDS
  rw [hkdisc] at hkeys
  have hoJ : Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o =
      o + leafCount (CExpr.tensor (Cat.idPorts r.program (Cat.ports r.program (cR.1 ++ cL.1)))
        (Cat.cupPorts r.program (dualPorts (Cat.ports r.program cJ.1)))) +
      leafCount (CExpr.tensor (CExpr.comp (.tensor (Cat.idPorts r.program (Cat.ports r.program cR.1))
        (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1)) true cL.1 cLt.2 xL))
        (.tensor (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1)) true cR.1 cRt.2 xR)
          (Cat.idPorts r.program (Cat.ports r.program cLt.2)))) (Cat.idPorts r.program (Cat.ports r.program cJ.1))) +
      leafCount (Cat.idPorts r.program (dualPorts (Cat.ports r.program cJ.1))) := by
    rw [Record.childOff, hx]
    simp [PlusCatalogue.rotMapE, compressedBase, Nat.add_assoc]
  rw [hoJ]
  exact rotChild_seat hinode hin hf hL' hv hp hΔj hpre hRsh hLsh hSsh hsl hnpos hkeys


end Step

end SymPlGH.Paper.Section14Record
