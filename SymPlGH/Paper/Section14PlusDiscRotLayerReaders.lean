module

public import SymPlGH.Paper.Section14PlusDiscRotReadKeys

/-!
# The readers of the sides of the map of a rotated form under the letter map (Section 14.10, Lemma 14.47)

A reader of the layer of the sides of the expansion of a map of a rotated form is the reader after the transport of the
current of a side `s` past a port `u` (key `.trans i s u`); its letter is a letter of the layer, and the letter map
sends it to the target of the image of the segment `u` of the current of the side read at the original disc
(`rotSidesRead_sync`), which is the letter read by the reader at the source of the inclusion of the side (`u = 0`) or of
the seam `u`. That reader stands in the disc of the root at the actual disc from the variable of the original disc
(`readSeat`), where the keys of the disc of the node list `.trans i s u` (`rotRead_key`): `rotLayer_reader`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

section Letters

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **The letter read by a variable is a letter of the expression.** -/
theorem isLetterOf_of_varLetters : ∀ (c : CExpr S) (vb o : ℕ) (x : ℕ × ℕ) (v : ℕ), (x, v) ∈ varLetters c vb o →
    IsLetterOf ws c o x
  | .comp f g, vb, o, x, v, h => by
      rcases List.mem_append.mp h with h | h
      · exact (isLetterOf_of_varLetters f vb o x v h).compL
      · exact (isLetterOf_of_varLetters g _ _ x v h).compR
  | .tensor f g, vb, o, x, v, h => by
      rcases List.mem_append.mp h with h | h
      · exact (isLetterOf_of_varLetters f vb o x v h).tensL
      · exact (isLetterOf_of_varLetters g _ _ x v h).tensR
  | .read a, vb, o, x, v, h => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨le_rfl, by simp [leafCount], ?_⟩
      show _ < lettersOfLeaf ws _ o o
      rw [lettersOfLeaf_leaf (ws := ws) rfl]
      simp [pieceLets]
  | .select ls, vb, o, x, v, h => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j, hj, ⟨rfl⟩, rfl⟩ := h
      refine ⟨le_rfl, by simp [leafCount], ?_⟩
      show _ < lettersOfLeaf ws _ o o
      rw [lettersOfLeaf_leaf (ws := ws) rfl]
      simp [pieceLets]
      omega
  | .occ _, _, _, _, _, h => by simp [varLetters] at h
  | .table _ _ _, _, _, _, _, h => by simp [varLetters] at h
  | .identity _, _, _, _, _, h => by simp [varLetters] at h
  | .cup _, _, _, _, _, h => by simp [varLetters] at h
  | .cap _, _, _, _, _, h => by simp [varLetters] at h

end Letters

variable {P : PlusData}

theorem rotSideSI_snd {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))} {n : ℕ}
    (s : Bool) {u : ℕ} (hu : u < n) (hside : (if s then oR else oL).isSome = true) :
    (rotSideSI oR oL ss n s u).2 = (0, 1) := by
  cases s with
  | true =>
      obtain ⟨sp, rfl⟩ := Option.isSome_iff_exists.mp (by simpa using hside)
      simp only [rotSideSI, ↓reduceIte, rotSideSIR]
      split_ifs <;> rfl
  | false =>
      obtain ⟨sp, rfl⟩ := Option.isSome_iff_exists.mp (by simpa using hside)
      simp only [rotSideSI, Bool.false_eq_true, ↓reduceIte, rotSideSIL]
      split_ifs <;> rfl

section Layer

variable {Cat : PlusCatalogue P}
  {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
  {c₂ : List Item} {cJ cR cL cLt cRt : List Item × List Item} {dJ Gf Δ : Disc Letter (Section14Composite.Piece P)}
  {o : ℕ} {U : ℕ × ℕ → Prop} {σ : ℕ → ℕ} {path : List Step} {R' : Word}
  {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {E₀ E : List LetterEntry}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐜𝐃" => flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ)
local notation "𝐨𝐝" => compressedBase 𝐜𝐃 path 0
local notation "𝐥𝐦" => Record.letterMapD' Cat K r leg cands ext g 𝐜𝐃
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)
local notation "𝐍" => (portLens 𝐖 (Cat.ports r.program cJ.1)).sum
local notation "𝐩𝐬" => Cat.ports r.program cJ.1
local notation "𝐪𝐬" => Section14Composite.leafPorts Cat r.program (Cat.pws r.program 𝐩𝐬)
local notation "𝐘" => WordNode.dualWord (Cat.pws r.program 𝐩𝐬)
local notation "𝐩" => (⟨.pairing, Cat.capPorts r.program 𝐪𝐬, 𝐘 ++ Cat.pws r.program 𝐩𝐬, []⟩ : Section14Composite.Piece P)
local notation "𝐝" => Disc.pairing Gf [] 𝐘 R' 𝐩
local notation "𝐝₀" => rotDisc' Cat r.program oR oL ss cJ.1 c₂ dJ
local notation "𝐒" => rotSidesEntries Cat r.program oR oL ss cJ cR cL cLt cRt o
local notation "𝐃" => dualPorts 𝐩𝐬
local notation "𝐬" x:arg => rotSidesSym Cat r.program oR oL ss cJ o x

/-- **The letter map at a reader of the layer of the sides**: the letter of the reader after the transport of the
current of a present side `s` past the port `u` goes to the letter read by the reader at the source of the inclusion of
the side or of the seam `u`, which stands in the disc of the root from the variable of the original disc, counted from
the place of the actual disc. -/
theorem rotLayer_reader {nd tR tL j k iD vbD : ℕ} (hnd : r.exprs.getD nd (.cup 0) = .rotMap tR tL j k)
    (h : DiscInnerE 𝐊 isDiscL splitAtL cutAtL 𝐝₀ E₀ 𝐝 E σ)
    (hf : FamDiscAt Δ path 𝐝) (hL : ∀ e ∈ E, UnderE path e 𝐄)
    (hv : 𝐝₀.Valid 𝐊)
    (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, g b o rotOneTag [p,u,v] (o,p) = some (b+u,v))
    (hn : 𝐃 ≠ []) (hss : SeamsShaped oR oL ss 𝐃.length)
    (hsub : ∀ e ∈ 𝐒, e ∈ E₀)
    (hR : SidePieceShape Cat K r nd 0 3 oR) (hLs : SidePieceShape Cat K r nd 1 2 oL)
    (hS : SeamsShape Cat K r nd oR oL ss) (hsl : ss.length + 1 = (rotPorts Cat r.program cJ.1).length)
    (hp : PosAt 𝐜𝐃 (𝐅 𝐝) 𝐨𝐝 iD vbD)
    {x : ℕ × ℕ} (hx : IsLetterOf 𝐖 (layerE Cat r.program 𝐃 (sideCurs oR) (sideCurs oL))
      (rotSidesLeafB Cat r.program oR oL cJ o) x) (hU : U x)
    (s : Bool) {u : ℕ} (hu : u < 𝐃.length) (hside : (if s then oR else oL).isSome = true)
    (hsym : 𝐬 x = rotSideSI oR oL ss 𝐃.length s u) :
    (𝐥𝐦 x, vbD + wireBaseV (𝐅 𝐝₀) (rotSideSI oR oL ss 𝐃.length s u).1 0) ∈ varLetters 𝐜𝐃 0 0 := by
  have hmem : partL (𝐬 x).1 x.1 (.ext rotOneTag [x.2, (𝐬 x).2.1, (𝐬 x).2.2]) ∈ 𝐒 :=
    List.mem_append_right _ (sidePartEntries_mem hx.1 hx.2.1 hx.2.2)
  have hlm := rotSidesRead_sync (U := U) h hf hL hv hext hap hg hn hss hsub _ hmem x _
    (by rw [letterAtEntry_partL, if_pos rfl]) hU
  rw [hsym, rotSideSI_snd s hu hside] at hlm
  simp only [Nat.add_zero] at hlm
  obtain ⟨ji, kI, b₀, v, hji, hhead⟩ := rotRead_head (dJ := dJ) hnd hR hLs hS hsl hn s hu hside
  have hw : 𝐘.length = 𝐍 := by
    rw [portLens_sum]
    simp [WordNode.dualWord, PlusCatalogue.portsWord, PlusCatalogue.pws]
  have hlg : Record.discLeg Cat K r nd ji 0 b₀ = .read (P.X.letterOf b₀) := by
    simp [discLeg_rotMap Cat K r hnd, hji]
  have hentry : ∃ o' k', partL (rotSideSI oR oL ss 𝐃.length s u).1 o' k' ∈ E₀ :=
    ⟨x.1, _, hsub _ (by rw [← hsym]; exact hmem)⟩
  obtain ⟨i', hpos⟩ := readSeat (G₀ := rotMidDisc Cat r.program oR oL ss (rotPorts Cat r.program cJ.1) dJ)
    (Y := 𝐘) (R := Cat.pws r.program (Cat.ports r.program c₂) ++ Cat.pws r.program 𝐩𝐬) h hv hhead (by omega)
    hentry hlg hp
  rw [hlm]
  exact varLetters_posAt hpos _ (List.mem_singleton.mpr rfl)

end Layer

end SymPlGH.Paper.Section14Record
