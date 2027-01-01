module

public import SymPlGH.Paper.Section14PlusWrapFamilyBandOwn
public import SymPlGH.Paper.Section14PlusWrapFamilyBandCrossOcc
public import SymPlGH.Paper.Section14PlusDiscTextGeometrySound

/-!
# Lemma 14.36: the right letters of the wraps by the blocks of a cut string

At a cup `(Y_i, b)` of `D⁺` at the leaf `o`, the port word of the cup is cut into blocks (`crossWrapsE`), each with the
key `wrapBlockKey`: the node `Y` of the block and its occurrence inside the own occurrence of the cup. That
occurrence lies in the port of the cup, at the offset `k` of the block, on the side of the block, and the letters of
the port of the cup from `k` on are the letters of the block (`wrapBlock_occ`). So in the read cup of the port word
`w` of the cup, the reader of the dual of the letter `j` of the block, at the place `2|w| - 1 - (k + j)`, is a turn
carried by the letter `k + j` of the leaf of the cup (`plusCrossWrap_car`), and it reads the dual of the letter `j`
of the block at the lift past the duals of the letters up to `j` of the block, from the lift `ρ` past the duals of
the letters of the port before the block (`plusCrossWrap_kind`). These are the premises of
`plusWrapBand_pos_false_at` and `plusWrapBand_pos_true_at` at the keys of the blocks: the numbers of the selected
word of the node of the block with the names of its occurrence are the numbers prescribed at those readers
(`plusCrossWrap_pos_false`, `plusCrossWrap_pos_true`). Every entry of the disc of a detached tree is such a wrap by
a block at a cup of `D⁺` (`crossWrapAt_detTreeE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

section Generic

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
  SymPlGH.Evaluation.Odd.Record

/-- **The readers of the duals of the letters of a block of a word** in the layer of readers of `w wᵛ`: the letter
`j` of the block at the offset `k` of `w` has its dual at the place `2|w| - 1 - (k + j)`, and past it the duals of
the letters of the block up to `j`, then those of the letters of `w` before the block. -/
theorem cupBlock_reads {α β : Type*} (lo : α → β) (dl : α → α) (w Xs : List α) (k : ℕ)
    (hb : k + Xs.length ≤ w.length) (hl : ∀ m < Xs.length, w[k + m]? = Xs[m]?) (j : ℕ) (hj : j < Xs.length) :
    (w.map lo ++ (w.map fun x => lo (dl x)).reverse)[2 * w.length - 1 - (k + j)]? = some (lo (dl Xs[j])) ∧
      (w.map lo ++ (w.map fun x => lo (dl x)).reverse).drop (2 * w.length - 1 - (k + j)) =
        ((Xs.map fun x => lo (dl x)).take (j + 1)).reverse ++
          (w.map lo ++ (w.map fun x => lo (dl x)).reverse).drop (2 * w.length - k) := by
  have hU : (w.map fun x => lo (dl x)).length = w.length := List.length_map _
  have hA : (w.map lo).length = w.length := List.length_map _
  refine ⟨?_, ?_⟩
  · rw [List.getElem?_append_right (by rw [hA]; omega), hA,
      List.getElem?_reverse (by rw [hU]; omega), hU, List.getElem?_map,
      show w.length - 1 - (2 * w.length - 1 - (k + j) - w.length) = k + j by omega, hl j hj,
      List.getElem?_eq_getElem hj]
    rfl
  · have e1 : 2 * w.length - 1 - (k + j) = (w.map lo).length + (w.length - 1 - (k + j)) := by rw [hA]; omega
    have e2 : 2 * w.length - k = (w.map lo).length + (w.length - k) := by rw [hA]; omega
    rw [e1, e2, drop_append_length, drop_append_length, List.drop_reverse, List.drop_reverse, hU,
      show w.length - (w.length - 1 - (k + j)) = k + (j + 1) by omega, show w.length - (w.length - k) = k by omega,
      List.take_add, List.reverse_append]
    congr 2
    apply List.ext_getElem?
    intro n
    rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_map, List.getElem?_map]
    split_ifs with hn
    · rw [hl n (by omega)]
    · rfl

/-- **Every leaf of a compressed expression stands at a path**, whose first leaf is the leaf. -/
theorem exists_compressedSub_of_leaf {n : ℕ} {S : CouponSignature n} :
    ∀ (c : CExpr S) (o : ℕ) (x : ℕ × CExpr S), x ∈ leavesFrom c o →
      ∃ p, compressedSub c p = some x.2 ∧ compressedBase c p o = x.1
  | .comp f g, o, x, hx => by
      simp only [leavesFrom, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨p, h1, h2⟩ := exists_compressedSub_of_leaf f o x hx
        exact ⟨.compL :: p, h1, h2⟩
      · obtain ⟨p, h1, h2⟩ := exists_compressedSub_of_leaf g _ x hx
        exact ⟨.compR :: p, h1, h2⟩
  | .tensor f g, o, x, hx => by
      simp only [leavesFrom, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨p, h1, h2⟩ := exists_compressedSub_of_leaf f o x hx
        exact ⟨.tens_l :: p, h1, h2⟩
      · obtain ⟨p, h1, h2⟩ := exists_compressedSub_of_leaf g _ x hx
        exact ⟨.tens_r :: p, h1, h2⟩
  | .occ _, o, x, hx | .read _, o, x, hx | .table _ _ _, o, x, hx | .identity _, o, x, hx | .cup _, o, x, hx
  | .cap _, o, x, hx | .select _, o, x, hx => by
      simp only [leavesFrom, List.mem_singleton] at hx
      subst hx
      exact ⟨[], rfl, rfl⟩

/-- The length of a port word is the length of the word of its node. -/
theorem portWordAt_length_word (ws : WordProgram) (q : ℕ × Bool) : (portWordAt ws q).length = (ws.word q.1).length := by
  unfold portWordAt
  split <;> simp [length_dualWord]

end Generic

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-! ## The blocks of a cut string at a cup -/

section Closed

variable (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
  (ha : Cat.flatAddr r.program = flatAddrD wl r.program) (hb : Backward r.program)
  (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
  (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)

include hf ha hb htr hcov hc hinv hflat in
/-- **The occurrence of the key of a block of a cut string at a cup**: the block `k` of the cut of the node `i` read
as `b` at the cup at the leaf `o`, of node `Y` and occurrence `a`, when its port word is not empty: `a` is on the
path of `Y`, its occurrence of `D⁺` stands at the port of the cup on the side of the block, inside the port word of
the cup, and the letters of the port word of the cup from its offset on are those of the port word of `Y` on the side
of the block. -/
theorem wrapBlock_occ {o i : ℕ} {b : Bool} (hi : i < r.program.length)
    (hcup : (o, CExpr.cup (Cat.flatAddr r.program i, b)) ∈ leavesFrom (Record.plusD Cat K r) 0) (cuts : List ℕ)
    {k : ℕ} (hk : k < (refsCut Cat r.program (i + 1) i b cuts).length) {z : (ℕ × Bool) × Occ}
    (hz : (wrapRefs Cat r o i b cuts).getD k ((0, false), ([], 0)) = z)
    (hne : portWordAt (Record.tws Cat K r) (Cat.flatAddr r.program z.1.1, z.1.2) ≠ []) :
    Cat.flatAddr r.program z.1.1 < Cat.n0 r.program ∧
      z.2 ∈ (Record.ribbonDiagram Cat K r).path (Cat.flatAddr r.program z.1.1) ∧
      (Record.occOf Cat K r z.2).leaf = o ∧ (Record.occOf Cat K r z.2).port = 0 ∧
      (Record.occOf Cat K r z.2).rev = z.1.2 ∧
      (Record.occOf Cat K r z.2).off + (portWordAt (Record.tws Cat K r) (Cat.flatAddr r.program z.1.1, z.1.2)).length ≤
        (portWordAt (Record.tws Cat K r) (Cat.flatAddr r.program i, b)).length ∧
      ∀ m < (portWordAt (Record.tws Cat K r) (Cat.flatAddr r.program z.1.1, z.1.2)).length,
        (portWordAt (Record.tws Cat K r) (Cat.flatAddr r.program i, b))[(Record.occOf Cat K r z.2).off + m]? =
          (portWordAt (Record.tws Cat K r) (Cat.flatAddr r.program z.1.1, z.1.2))[m]? := by
  set q := (refsCut Cat r.program (i + 1) i b cuts).getD k (0, false) with hqdef
  have hq : (refsCut Cat r.program (i + 1) i b cuts)[k]? = some q := by
    rw [hqdef, List.getD_eq_getElem _ _ hk, List.getElem?_eq_getElem hk]
  have hqi := p36_refsCut_bound Cat r.program hb (i + 1) i b cuts hi q (List.mem_of_getElem? hq)
  have hmap := congrArg (fun l => l[k]?) (refsAt_map Cat r.program (i + 1) i b ([], encB ⟨o, 0, 0, b⟩) cuts)
  simp only [List.getElem?_map, hq] at hmap
  obtain ⟨⟨q', a⟩, hz', hq'⟩ := Option.map_eq_some_iff.mp hmap
  change q' = q at hq'
  subst q'
  have hzz : z = (q, a) := by
    rw [← hz, List.getD_eq_getElem?_getD]
    show ((refsAt Cat r.program (i + 1) i b ([], encB ⟨o, 0, 0, b⟩) cuts)[k]?).getD _ = (q, a)
    rw [hz', Option.getD_some]
  subst hzz
  have hw := wrap_oflat_word (Cat := Cat) (K := K) hqi q.2
  have hne' : oflat Cat r.program q.1 q.2 ≠ [] := by rw [hw]; exact hne
  obtain ⟨a', ha', -, hpath, -, -, hlo, hpo, hrev, -⟩ :=
    wrapRefs_get wl hf ha hb htr hcov hc hinv hflat hi hcup cuts hq hne'
  have haa : a' = a := by
    have e : (wrapRefs Cat r o i b cuts)[k]? = some (q, a) := hz'
    rw [ha'] at e
    simpa using e
  subst haa
  have hX := (occOf_mem_pathOf hpath).1
  have hB := occAt_of_mem_path htr hcov hc hinv hflat hpath
  have hcupT := Record.bend_tagged htr hcov (Or.inl rfl) hcup
  rw [← hlo] at hcupT
  obtain ⟨-, hbd, hlet⟩ := occAt_cup_getElem? hB hcupT
  rw [hrev] at hlet
  have hlen := portWordAt_length_word (Record.tws Cat K r) (Cat.flatAddr r.program q.1, q.2)
  refine ⟨hX, hpath, hlo, hpo, hrev, by rw [hlen]; exact hbd, fun m hm => hlet m (by rw [← hlen]; exact hm)⟩

end Closed

/-! ## The entries of the discs of the detached trees are wraps by blocks -/

/-- **A wrap by a block of a cut string at a cup of `D⁺`**: an entry at a position ending in the wrap number `k`, by
the string of the block `k` of the cut `cuts` of the node `i` read as `b`, whose cup stands at the leaf `o` of `D⁺`,
with the key of that block. -/
def Record.CrossWrapAt (x : GeomEntry) : Prop :=
  ∃ (pre : List Step) (o i : ℕ) (b : Bool) (cuts : List ℕ) (k : ℕ), i < r.program.length ∧
    (o, CExpr.cup (Cat.flatAddr r.program i, b)) ∈ leavesFrom (Record.plusD Cat K r) 0 ∧
    k < (refsCut Cat r.program (i + 1) i b cuts).length ∧
    x = (pre ++ p36WrapSteps k,
      Cat.pws r.program [(Cat.flatAddr r.program ((refsCut Cat r.program (i + 1) i b cuts).getD k (0, false)).1,
        ((refsCut Cat r.program (i + 1) i b cuts).getD k (0, false)).2)],
      wrapBlockKey Cat r o i b cuts k)

/-- The entries of the wraps by the blocks of a cut string at a cup are wraps by blocks. -/
theorem crossWrapAt_crossWrapsE {o i : ℕ} {b : Bool} (hi : i < r.program.length)
    (hcup : (o, CExpr.cup (Cat.flatAddr r.program i, b)) ∈ leavesFrom (Record.plusD Cat K r) 0) (cuts : List ℕ) :
    ∀ x ∈ crossWrapsE Cat r o i b cuts, Record.CrossWrapAt Cat K r x := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  exact ⟨[], o, i, b, cuts, k, hi, hcup, List.mem_range.mp hk, rfl⟩

/-- Entries moved under a prefix stay wraps by blocks. -/
theorem crossWrapAt_prefE {es : List GeomEntry} (h : ∀ x ∈ es, Record.CrossWrapAt Cat K r x) (pre : List Step) :
    ∀ x ∈ prefE pre es, Record.CrossWrapAt Cat K r x := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨pre', o, i, b, cuts, k, hi, hcup, hk, rfl⟩ := h y hy
  exact ⟨pre ++ pre', o, i, b, cuts, k, hi, hcup, hk, by simp⟩

section Trees

variable (hb : Backward r.program)

include hb in
/-- **The entries of a listed readout are wraps by blocks** (`detReadE`): at each absorbed crossing, the blocks of
the dual of the string of the crossing at its cup. -/
theorem crossWrapAt_detReadE (i : ℕ) (s : Bool) (k : ℕ) : ∀ (d p j o : ℕ) (G : List ℕ), p < r.program.length →
    WrapReadAt Cat K r i s k d p j o → ∀ x ∈ Record.detReadE Cat K r k d p o G, Record.CrossWrapAt Cat K r x
  | 0, p, j, o, G, _, _ => by simp [Record.detReadE]
  | d + 1, p, j, o, G, hp, h => by
      intro x hx
      rcases hs : readoutSplit r.program p with _ | ⟨a, b⟩
      · simp [Record.detReadE, hs] at hx
      simp only [Record.detReadE, hs, List.mem_append] at hx
      obtain ⟨hcup, hnext⟩ := h.step hs
      obtain ⟨hap, hbp⟩ := PlusCatalogue.readoutSplit_kids_lt hb p hp hs
      rcases hx with hx | hx
      · exact crossWrapAt_crossWrapsE Cat K r (by omega) hcup _ x hx
      · exact crossWrapAt_prefE Cat K r (crossWrapAt_detReadE i s k d b j (o + 16) _ (by omega) hnext) _ x hx

include hb in
mutual
/-- **The entries of the disc of a subtree of a detached tree are wraps by blocks** (`detTreeE`): at every crossing,
the blocks of its cut string at its cup, the entries inside it moved under the wraps. -/
theorem crossWrapAt_detTreeE (i : ℕ) (s : Bool) : ∀ (t : RTree) (j o : ℕ) (G : List ℕ), TreeNodesIn r.program t →
    WrapTreeAt Cat K r i s t j o → ∀ x ∈ Record.detTreeE Cat K r i s t j o G, Record.CrossWrapAt Cat K r x
  | .equality cs, j, o, G, hn, h => by
      simp only [Record.detTreeE]
      exact crossWrapAt_detForestE i s cs j o G hn h.equality
  | .crossing _ p inv c, j, o, G, hn, h => by
      obtain ⟨hcup, hnext⟩ := h.crossing
      intro x hx
      simp only [Record.detTreeE, List.mem_append] at hx
      rcases hx with hx | hx
      · exact crossWrapAt_crossWrapsE Cat K r hn.1 hcup _ x hx
      · exact crossWrapAt_prefE Cat K r (crossWrapAt_detTreeE i s c j (o + 16) _ hn.2 hnext) _ x hx
  | .readout _ k p d, j, o, G, hn, h => by
      simp only [Record.detTreeE]
      exact crossWrapAt_detReadE Cat K r hb i s k d p j o G hn h.readout
  | .corner _, j, o, G, _, _ => by simp [Record.detTreeE]

/-- **The entries of the disc of the further subtrees at an equality tensor are wraps by blocks** (`detForestE`). -/
theorem crossWrapAt_detForestE (i : ℕ) (s : Bool) : ∀ (ts : RForest) (j o : ℕ) (G : List ℕ), ForestNodesIn r.program ts →
    WrapForestAt Cat K r i s ts j o → ∀ x ∈ Record.detForestE Cat K r i s ts j o G, Record.CrossWrapAt Cat K r x
  | .nil, j, o, G, _, _ => by simp [Record.detForestE]
  | .cons t .nil, j, o, G, hn, h => by
      simp only [Record.detForestE]
      exact crossWrapAt_detTreeE i s t j o G hn.1 h.single
  | .cons t (.cons t' ts), j, o, G, hn, h => by
      obtain ⟨tj, rj, htj, hrj, hR, hT⟩ := h.cons
      intro x hx
      simp only [Record.detForestE, htj, hrj, Option.map_some, Option.getD_some, List.mem_append] at hx
      rcases hx with hx | hx
      · exact crossWrapAt_prefE Cat K r (crossWrapAt_detForestE i s (.cons t' ts) tj.2 (o + 6) G hn.2 hR) _ x hx
      · exact crossWrapAt_prefE Cat K r (crossWrapAt_detTreeE i s t (j + 1) _ _ hn.1 hT) _ x hx
end

end Trees

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false


/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The slot width of the expansion. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The lifted letters of the expansion on the letters of its names. -/
local notation "𝐓𝐋" => routeLifted (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The global slots of the expansion. -/
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The global slot of a fixed slot. -/
local notation "𝐬𝐟" => (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ
/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The operation of the datum. -/
local notation "𝛗" => plusDI_op X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
/-- The Mal'tsev property of the operation. -/
local notation "𝐡𝐦" => plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
/-- The operation preserves the family. -/
local notation "𝐡𝐟" => plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
/-- The bijections of the strings. -/
local notation "𝐆" => plusG X 𝐡𝐦 𝐡𝐟
/-- The bijections of the strings read on the global slots. -/
local notation "𝐆𝐋" => plusGL X 𝐡𝐦 𝐡𝐟
/-- The list of a bijection of the strings. -/
local notation "𝐇" => plusGLHom X 𝐡𝐦 𝐡𝐟
/-- The summands: pairs of a lift and a block. -/
local notation "𝛀" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
/-- The visible classes, and none. -/
local notation "𝐊𝐜" => Option (Fin (plusVisibleClasses X (routeTyping X) (concExtra X)).classes)
/-- The offsets. -/
local notation "𝐎𝐟" => Equiv.Perm (ClassVariant D DL DR C)
/-- The letters of the names. -/
local notation "𝐍𝐦" => Fin (2 * (routeKeyData X (routeTyping X)).names.length)
/-- The chosen block. -/
local notation "𝐜₀" => Classical.arbitrary (Fin (plusML X (routeTyping X) (concExtra X)).blocks)
/-- The letters of the nodes, read as line letters. -/
local notation "𝐥𝐭" => plusLineLetterOf X S (plusOldLetter X)
/-- The letters of the nodes are line letters. -/
local notation "𝐡𝐱" => plusLineLetterOf_isLine X S (plusOldLetter X) (plusOldLetter_isLine X)

local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => runWs X Cp r
local notation "𝐜𝐭" => runText X Cp r
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0

local notation "𝐃𝐠" => Record.ribbonDiagram (𝐂) (𝐊) r
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐥" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐋𝐇" => listHom (concHτ X).act (concHτ X).mul

local notation "𝐅𝐭" => plusFAt X S Cp₀ finite hcoupon words input (some ⟨r, t⟩)
local notation "𝐀" => Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))
local notation "𝐊𝐩" => plusKinds (concreteCat X) (Record.program r)
local notation "𝐰𝐫" => Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r
local notation "𝐥𝐗" => (plusX X (routeTyping X) (concExtra X)).letterOf
/-- The lists of the leaves read in the bijections of the strings. -/
local notation "𝐥𝐯" => fun z ℓ => 𝐇 (plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ)
/-- The names of the leaves. -/
local notation "𝐧𝐮" => plusNu X r t.hE words (fun s => ⟨0, hpos s⟩) (plusStS X r t.hE words (plusZeroSl X))
/-- The right front of a wrap by the band `Xs` read off the front numbers. -/
local notation "𝐭𝐅" => frontOfNums (Xs.map fun x => (𝐥) (dualLetter x))
  (fun m => plusFrontVarNums X r t (plusRouteHid X r t) fv z (Xs.length + (d.front (𝐊𝐩)).length + (Xs.length - 1 - m)))

/-- The right front of a wrap by the band `Xs` read off the numbers prescribed at the coordinates `Cf`. -/
local notation "𝐭𝐂" => frontOfNums (Xs.map fun x => (𝐥) (dualLetter x))
  (fun m => plusPresNum (𝐰) t.hE (plusRouteHid X r t) z (Cf m))

local notation "𝐇𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)

/-- The cup of the cut string. -/
local notation "𝐪𝐢" => ((𝐂).flatAddr r.program i, b)
/-- The port word of the cup. -/
local notation "𝐰𝐢" => portWordAt (𝐰) ((𝐂).flatAddr r.program i, b)
/-- The node of the key of the block. -/
local notation "𝐘𝐤" => (𝐂).flatAddr r.program zk.1.1
/-- The string of the block: the port word of its node on the side of the block. -/
local notation "𝐗𝐤" => portWordAt (𝐰𝐫) ((𝐂).flatAddr r.program zk.1.1, zk.1.2)
/-- The offset of the block in the port of the cup. -/
local notation "𝐟𝐤" => (Record.occOf 𝐂 𝐊 r zk.2).off
/-- The coordinates of the readers of the duals of the letters of the block in the read cup. -/
local notation "𝐂𝐤" => fun m => offAt t.E p' + (3 * (2 * (portWordAt (𝐰) ((𝐂).flatAddr r.program i, b)).length - 1 -
  ((Record.occOf 𝐂 𝐊 r zk.2).off + m)) + 2 +
  (1 + Expr.arity (wordCup (𝐥) (𝐜𝐮) (portWordAt (𝐰) ((𝐂).flatAddr r.program i, b)))))
/-- The lift past the duals of the letters of the port of the cup before the block. -/
local notation "𝐫𝐤" => leftLift (𝐓𝐋𝐔).σ ((((portWordAt (𝐰) ((𝐂).flatAddr r.program i, b)) ++
  WordNode.dualWord (portWordAt (𝐰) ((𝐂).flatAddr r.program i, b))).map (𝐥)).drop
  (2 * (portWordAt (𝐰) ((𝐂).flatAddr r.program i, b)).length - (Record.occOf 𝐂 𝐊 r zk.2).off)) ρc
/-- The right front of the wrap by the block read off the numbers prescribed at its readers. -/
local notation "𝐭𝐊" => frontOfNums ((𝐗𝐤).map fun x => (𝐥) (dualLetter x))
  (fun m => plusPresNum (𝐰) t.hE (plusRouteHid X r t) z ((𝐂𝐤) m))

set_option maxHeartbeats 6000000

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
/-- **The occurrence of the key of a block of a cut string at a cup of the compressed text**, in a closed record of
the run (`wrapBlock_occ`). -/
theorem plusCrossWrap_block {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) {p' : List Step} {o i : ℕ} {b : Bool}
    (hi : i < r.program.length) (hp' : compressedSub (𝐜𝐭) p' = some (.cup ((𝐂).flatAddr r.program i, b)))
    (ho : compressedBase (𝐜𝐭) p' 0 = o) (cuts : List ℕ) {k : ℕ}
    (hk : k < (refsCut (𝐂) r.program (i + 1) i b cuts).length) {zk : (ℕ × Bool) × Occ}
    (hzk : (wrapRefs (𝐂) r o i b cuts).getD k ((0, false), ([], 0)) = zk) (hne : 𝐗𝐤 ≠ []) :
    𝐘𝐤 < (𝐂).n0 r.program ∧ zk.2 ∈ (𝐃𝐠).path (𝐘𝐤) ∧
      (Record.occOf 𝐂 𝐊 r zk.2).leaf = o ∧ (Record.occOf 𝐂 𝐊 r zk.2).port = 0 ∧
      (Record.occOf 𝐂 𝐊 r zk.2).rev = zk.1.2 ∧ 𝐟𝐤 + (𝐗𝐤).length ≤ (𝐰𝐢).length ∧
      ∀ m < (𝐗𝐤).length, (𝐰𝐢)[𝐟𝐤 + m]? = (𝐗𝐤)[m]? := by
  obtain ⟨hc, -, -, -, hri, hpl, -, -, -, -⟩ := S.pieces.outcome_spec h
  have hflat := flatTops_flatD (concreteCat X) (routeBlocks X).wl (fun _ => rfl) (fun _ => rfl) r.program
  have hs : SitsAt (𝐂) r.program (𝐜𝐭) (𝐜𝐭) 0 := subAt_self _
  have he : (o, CExpr.cup ((𝐂).flatAddr r.program i, b)) ∈ leavesFrom (𝐜𝐭) 0 := by
    have e := (hs.of_compressedSub hp').2.1 _ (List.mem_singleton_self _)
    exact ho ▸ e
  exact wrapBlock_occ (𝐂) (𝐊) r (routeBlocks X).wl rfl rfl hri.backward
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) hpl.covered hc hpl.runs hflat hi he cuts hk hzk hne

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The turns of the readers of the duals of the letters of a block**: at the cup `(Y_i, b)` at the position `p'`
of the compressed text, standing at the leaf `o`, the reader of the dual of the letter `m` of the block `k` of a cut,
at the offset `𝐟𝐤` of the port of the cup, is a turn carried by the letter `𝐟𝐤 + m` of the leaf of the cup. -/
theorem plusCrossWrap_car {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r) {p' : List Step} {o i : ℕ}
    {b : Bool} (hi : i < r.program.length)
    (hp' : compressedSub (𝐜𝐭) p' = some (.cup ((𝐂).flatAddr r.program i, b)))
    (ho : compressedBase (𝐜𝐭) p' 0 = o) (cuts : List ℕ) {k : ℕ}
    (hk : k < (refsCut (𝐂) r.program (i + 1) i b cuts).length) {zk : (ℕ × Bool) × Occ}
    (hzk : (wrapRefs (𝐂) r o i b cuts).getD k ((0, false), ([], 0)) = zk) :
    ∀ m < (𝐗𝐤).length, ∃ n, ∃ hn : n < (𝐰𝐜).length, (𝐂𝐤) m = (𝐰𝐜)[n] ∧ ((o, 𝐟𝐤 + m), n) ∈ (𝐓𝐬) := by
  intro m hm
  by_cases hne : 𝐗𝐤 = []
  · exact absurd hm (by rw [hne]; exact Nat.not_lt_zero _)
  obtain ⟨-, -, -, -, -, hbound, -⟩ := plusCrossWrap_block X S h hi hp' ho cuts hk hzk hne
  have hN : 𝐟𝐤 + m < (𝐰𝐢).length := by omega
  obtain ⟨h1, h2⟩ := compressedSub_cup_at (X := 𝐗) (ws := 𝐰) (𝐇𝐝) plusTabTurns hp' t.hE
    (2 * (𝐰𝐢).length - 1 - (𝐟𝐤 + m)) (by omega)
  obtain ⟨hn, he⟩ := List.getElem?_eq_some_iff.mp h1
  refine ⟨_, hn, he.symm, ?_⟩
  have hif : (if 2 * (𝐰𝐢).length - 1 - (𝐟𝐤 + m) < (𝐰𝐢).length then 2 * (𝐰𝐢).length - 1 - (𝐟𝐤 + m)
      else 2 * (𝐰𝐢).length - 1 - (2 * (𝐰𝐢).length - 1 - (𝐟𝐤 + m))) = 𝐟𝐤 + m := by
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]; omega
  rw [hif, ho] at h2
  exact h2

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The turns of the readers of the duals of the letters of a block read as it stands** (the premise `hcar` of
`plusWrapBand_pos_false_at`): the reader of the dual of the letter `j` of the block carries a turn by the letter `j`
of the occurrence of its key. -/
theorem plusCrossWrap_hcar_false {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r) {p' : List Step} {o i : ℕ}
    {b : Bool} (hi : i < r.program.length)
    (hp' : compressedSub (𝐜𝐭) p' = some (.cup ((𝐂).flatAddr r.program i, b)))
    (ho : compressedBase (𝐜𝐭) p' 0 = o) (cuts : List ℕ) {k : ℕ}
    (hk : k < (refsCut (𝐂) r.program (i + 1) i b cuts).length) {zk : (ℕ × Bool) × Occ}
    (hzk : (wrapRefs (𝐂) r o i b cuts).getD k ((0, false), ([], 0)) = zk)
    (hbit : zk.1.2 = false) :
    ∀ j < (𝐗𝐤).length, ∃ n, ∃ hn : n < (𝐰𝐜).length,
      (𝐂𝐤) j = (𝐰𝐜)[n] ∧ (blockLetter (𝐰𝐫) (𝐘𝐤) (Record.occOf 𝐂 𝐊 r zk.2) j, n) ∈ (𝐓𝐬) := by
  intro j hj
  by_cases hne : 𝐗𝐤 = []
  · exact absurd hj (by rw [hne]; exact Nat.not_lt_zero _)
  obtain ⟨-, -, hleaf, hport, hrev, -, -⟩ := plusCrossWrap_block X S h hi hp' ho cuts hk hzk hne
  obtain ⟨n, hn, e1, e2⟩ := plusCrossWrap_car X S h t hi hp' ho cuts hk hzk j hj
  refine ⟨n, hn, e1, ?_⟩
  have hbl : blockLetter (𝐰𝐫) (𝐘𝐤) (Record.occOf 𝐂 𝐊 r zk.2) j = (o, 𝐟𝐤 + j) := by
    simp only [blockLetter, hleaf, hport, hrev, hbit, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  rw [hbl]
  exact e2

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The turns of the readers of the duals of the letters of a block read reversed** (the premise `hcar` of
`plusWrapBand_pos_true_at`): the reader of the dual of the letter `|Xs| - 1 - j` of the block carries a turn by the
letter `j` of the occurrence of its key. -/
theorem plusCrossWrap_hcar_true {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r) {p' : List Step} {o i : ℕ}
    {b : Bool} (hi : i < r.program.length)
    (hp' : compressedSub (𝐜𝐭) p' = some (.cup ((𝐂).flatAddr r.program i, b)))
    (ho : compressedBase (𝐜𝐭) p' 0 = o) (cuts : List ℕ) {k : ℕ}
    (hk : k < (refsCut (𝐂) r.program (i + 1) i b cuts).length) {zk : (ℕ × Bool) × Occ}
    (hzk : (wrapRefs (𝐂) r o i b cuts).getD k ((0, false), ([], 0)) = zk)
    (hbit : zk.1.2 = true) :
    ∀ j < (𝐗𝐤).length, ∃ n, ∃ hn : n < (𝐰𝐜).length,
      (𝐂𝐤) ((𝐗𝐤).length - 1 - j) = (𝐰𝐜)[n] ∧ (blockLetter (𝐰𝐫) (𝐘𝐤) (Record.occOf 𝐂 𝐊 r zk.2) j, n) ∈ (𝐓𝐬) := by
  intro j hj
  by_cases hne : 𝐗𝐤 = []
  · exact absurd hj (by rw [hne]; exact Nat.not_lt_zero _)
  obtain ⟨-, -, hleaf, hport, hrev, -, -⟩ := plusCrossWrap_block X S h hi hp' ho cuts hk hzk hne
  obtain ⟨n, hn, e1, e2⟩ := plusCrossWrap_car X S h t hi hp' ho cuts hk hzk ((𝐗𝐤).length - 1 - j) (by omega)
  refine ⟨n, hn, e1, ?_⟩
  have hlen : ((𝐰𝐫).word (𝐘𝐤)).length = (𝐗𝐤).length :=
    (portWordAt_length_word (𝐰𝐫) ((𝐂).flatAddr r.program zk.1.1, zk.1.2)).symm
  have hbl : blockLetter (𝐰𝐫) (𝐘𝐤) (Record.occOf 𝐂 𝐊 r zk.2) j = (o, 𝐟𝐤 + ((𝐗𝐤).length - 1 - j)) := by
    unfold blockLetter
    rw [hleaf, hport, hrev, hlen, ite_eq_left_of_eq_true _ _ (eq_true hbit)]
    exact Prod.ext rfl (by simp only; omega)
  rw [hbl]
  exact e2

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The readers of the duals of the letters of a block** (the premise `hkind` of `plusWrapBand_pos_false_at`): in
the read cup of the port word of the cup at `p'`, read at the lift `ρc`, the reader of the dual of the letter `j` of
the block reads it at the lift past the duals of the letters of the block up to `j`, from the lift `𝐫𝐤` past the
duals of the letters of the port before the block. -/
theorem plusCrossWrap_kind {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r) {p' : List Step} {o i : ℕ}
    {b : Bool} (hi : i < r.program.length)
    (hp' : compressedSub (𝐜𝐭) p' = some (.cup ((𝐂).flatAddr r.program i, b)))
    (ho : compressedBase (𝐜𝐭) p' 0 = o) (cuts : List ℕ) {k : ℕ}
    (hk : k < (refsCut (𝐂) r.program (i + 1) i b cuts).length) {zk : (ℕ × Bool) × Occ}
    (hzk : (wrapRefs (𝐂) r o i b cuts).getD k ((0, false), ([], 0)) = zk)
    (ρc : 𝐎𝐟) {Z G' : Type} {rds : Fin (𝐔).letters → ℕ}
    {lab : Z → Expr.Labels G' rds (readCup (𝐥) (𝐜𝐮) (𝐰𝐢))} {lab0 : Z → Expr.Labels G' rds t.E}
    {W : List (Fin (𝐔).letters)} {O : ℕ}
    (hD : DiscAt (𝐓𝐋𝐔).σ (readCup (𝐥) (𝐜𝐮) (𝐰𝐢)) lab 1 t.E lab0 p' W O ρc) :
    ∀ j (hj : j < (𝐗𝐤).length), (𝐓𝐋𝐔).kindAt 1 t.E ((𝐂𝐤) j) = .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ
      (((𝐗𝐤).map fun x => (𝐥) (dualLetter x)).take (j + 1)).reverse (𝐫𝐤)) ((𝐥) (dualLetter (𝐗𝐤)[j]))) := by
  intro j hj
  by_cases hne : 𝐗𝐤 = []
  · exact absurd hj (by rw [hne]; exact Nat.not_lt_zero _)
  obtain ⟨-, -, -, -, -, hbound, hlet⟩ := plusCrossWrap_block X S h hi hp' ho cuts hk hzk hne
  have hls : ((𝐰𝐢) ++ WordNode.dualWord (𝐰𝐢)).map (𝐥) =
      (𝐰𝐢).map (𝐥) ++ ((𝐰𝐢).map fun x => (𝐥) (dualLetter x)).reverse := by
    simp only [List.map_append, WordNode.dualWord, List.map_map, List.map_reverse]
    rfl
  obtain ⟨hb1, hd1⟩ := cupBlock_reads (𝐥) dualLetter (𝐰𝐢) (𝐗𝐤) (𝐟𝐤) hbound hlet j hj
  rw [← hls] at hb1 hd1
  obtain ⟨hlt, hkd⟩ := readCup_read_kind (𝐓𝐋𝐔) ρc (wordCup (𝐥) (𝐜𝐮) (𝐰𝐢)) _ _ hb1
  have hK := (DiscAt.kindAt (𝐓𝐋𝐔) hD _ hlt).trans hkd
  have hO : offAt t.E p' = O := by
    simpa only [List.append_nil, offAt_nil, Nat.add_zero] using (hD.offAt_append []).1
  rw [hd1, leftLift_append] at hK
  show (𝐓𝐋𝐔).kindAt 1 t.E (offAt t.E p' + _) = _
  rw [hO, Nat.add_comm]
  exact hK

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The readers of the duals of the letters of a block, from the inside** (the premise `hkind` of
`plusWrapBand_pos_true_at`). -/
theorem plusCrossWrap_kind_true {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r) {p' : List Step} {o i : ℕ}
    {b : Bool} (hi : i < r.program.length)
    (hp' : compressedSub (𝐜𝐭) p' = some (.cup ((𝐂).flatAddr r.program i, b)))
    (ho : compressedBase (𝐜𝐭) p' 0 = o) (cuts : List ℕ) {k : ℕ}
    (hk : k < (refsCut (𝐂) r.program (i + 1) i b cuts).length) {zk : (ℕ × Bool) × Occ}
    (hzk : (wrapRefs (𝐂) r o i b cuts).getD k ((0, false), ([], 0)) = zk)
    (ρc : 𝐎𝐟) {Z G' : Type} {rds : Fin (𝐔).letters → ℕ}
    {lab : Z → Expr.Labels G' rds (readCup (𝐥) (𝐜𝐮) (𝐰𝐢))} {lab0 : Z → Expr.Labels G' rds t.E}
    {W : List (Fin (𝐔).letters)} {O : ℕ}
    (hD : DiscAt (𝐓𝐋𝐔).σ (readCup (𝐥) (𝐜𝐮) (𝐰𝐢)) lab 1 t.E lab0 p' W O ρc) :
    ∀ j (hj : j < (𝐗𝐤).length), (𝐓𝐋𝐔).kindAt 1 t.E ((𝐂𝐤) ((𝐗𝐤).length - 1 - j)) =
      .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ (((𝐗𝐤).map fun x => (𝐥) (dualLetter x)).reverse.drop j) (𝐫𝐤))
        ((𝐥) (dualLetter (𝐗𝐤)[(𝐗𝐤).length - 1 - j]))) := by
  intro j hj
  have e := plusCrossWrap_kind X S h t hi hp' ho cuts hk hzk ρc hD ((𝐗𝐤).length - 1 - j) (by omega)
  rw [List.drop_reverse, List.length_map, show (𝐗𝐤).length - j = (𝐗𝐤).length - 1 - j + 1 by omega]
  exact e

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The numbers of the selected word of the key of a wrap by a block read as it stands** (the premise `hp` of
`visMatch_symm_band_of_pos` at the blocks of the cut strings, Rule 2 of the proof of Lemma 14.36): at a closed
record of the run, a point `z` of `Inv`, the cup `(Y_i, b)` at the position `p'` of the compressed text standing at
the leaf `o`, its read cup standing in the closed expression at the lift `ρc`, and the block `k` of a cut of its
string read as it stands, of node `Y` of old letters, with the names `a_o` of the occurrence `o` of its key, the
number at the position `j` of the selected word of `Y` standing at `π_Y 𝐫𝐤` is the number prescribed at the reader
of the dual of the letter `j` of the block. -/
theorem plusCrossWrap_pos_false {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {p' : List Step} {o i : ℕ} {b : Bool} (hi : i < r.program.length)
    (hp' : compressedSub (𝐜𝐭) p' = some (.cup ((𝐂).flatAddr r.program i, b)))
    (ho : compressedBase (𝐜𝐭) p' 0 = o) (cuts : List ℕ) {k : ℕ}
    (hk : k < (refsCut (𝐂) r.program (i + 1) i b cuts).length) {zk : (ℕ × Bool) × Occ}
    (hzk : (wrapRefs (𝐂) r o i b cuts).getD k ((0, false), ([], 0)) = zk) (hbit : zk.1.2 = false)
    (hold : ∀ l ∈ (𝐰𝐫).word (𝐘𝐤), l.1 ∈ (𝐂).oldNames)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) =
      (𝐋𝐇) (plusOccValue X Cp r (𝐘𝐤) zk.2 (List.ofFn (plusCodes (𝐰) t.hE z))))
    (ρc : 𝐎𝐟) {Z G' : Type} {rds : Fin (𝐔).letters → ℕ}
    {lab : Z → Expr.Labels G' rds (readCup (𝐥) (𝐜𝐮) (𝐰𝐢))} {lab0 : Z → Expr.Labels G' rds t.E}
    {W : List (Fin (𝐔).letters)} {O : ℕ}
    (hD : DiscAt (𝐓𝐋𝐔).σ (readCup (𝐥) (𝐜𝐮) (𝐰𝐢)) lab 1 t.E lab0 p' W O ρc) :
    ∀ j < (𝐭𝐊).length,
      (𝐓𝐃).posOf (stringSelOf (𝐃𝐠) 𝐥𝐯 𝐧𝐮 (𝐥𝐭 input) (plusSlotOfName X (𝐥𝐭 input))
        (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) (𝐘𝐤) g z
        (nodePerm (T := 𝐓𝐋) (𝐃𝐠) (𝐥𝐭 input) (𝐘𝐤) * (𝐫𝐤))) j = (𝐭𝐊).pos j := by
  by_cases hne : 𝐗𝐤 = []
  · intro j hj
    have htl : (𝐭𝐊).letters = (𝐗𝐤).map fun x => (𝐥) (dualLetter x) := frontOfNums_letters _ _
    have htlen : (𝐭𝐊).length = (𝐗𝐤).length := by
      have e := congrArg List.length htl
      simpa [TSel.letters] using e
    rw [htlen, hne] at hj
    exact absurd hj (Nat.not_lt_zero _)
  obtain ⟨hY, hpath, -⟩ := plusCrossWrap_block X S h hi hp' ho cuts hk hzk hne
  exact plusWrapBand_pos_false_at X S Cp₀ finite hcoupon h t words hpos hz hY hpath (by rw [hbit]) hold g hg
    (𝐫𝐤) (𝐂𝐤) (plusCrossWrap_kind X S h t hi hp' ho cuts hk hzk ρc hD)
    (plusCrossWrap_hcar_false X S h t hi hp' ho cuts hk hzk hbit)

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The numbers of the selected word of the key of a wrap by a block read reversed** (the premise `hp` of
`visMatch_fwd_band_of_pos` at the blocks of the cut strings, Rule 2 of the proof of Lemma 14.36): as
`plusCrossWrap_pos_false`, for a block read reversed; the number at the position `j` of the selected word of `Y`
standing at `𝐫𝐤` is the number prescribed at the reader of the dual of the letter `|Xs| - 1 - j` of the block. -/
theorem plusCrossWrap_pos_true {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {p' : List Step} {o i : ℕ} {b : Bool} (hi : i < r.program.length)
    (hp' : compressedSub (𝐜𝐭) p' = some (.cup ((𝐂).flatAddr r.program i, b)))
    (ho : compressedBase (𝐜𝐭) p' 0 = o) (cuts : List ℕ) {k : ℕ}
    (hk : k < (refsCut (𝐂) r.program (i + 1) i b cuts).length) {zk : (ℕ × Bool) × Occ}
    (hzk : (wrapRefs (𝐂) r o i b cuts).getD k ((0, false), ([], 0)) = zk) (hbit : zk.1.2 = true)
    (hold : ∀ l ∈ (𝐰𝐫).word (𝐘𝐤), l.1 ∈ (𝐂).oldNames)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) =
      (𝐋𝐇) (plusOccValue X Cp r (𝐘𝐤) zk.2 (List.ofFn (plusCodes (𝐰) t.hE z))))
    (ρc : 𝐎𝐟) {Z G' : Type} {rds : Fin (𝐔).letters → ℕ}
    {lab : Z → Expr.Labels G' rds (readCup (𝐥) (𝐜𝐮) (𝐰𝐢))} {lab0 : Z → Expr.Labels G' rds t.E}
    {W : List (Fin (𝐔).letters)} {O : ℕ}
    (hD : DiscAt (𝐓𝐋𝐔).σ (readCup (𝐥) (𝐜𝐮) (𝐰𝐢)) lab 1 t.E lab0 p' W O ρc) :
    ∀ j < (𝐭𝐊).length,
      (𝐓𝐃).posOf (stringSelOf (𝐃𝐠) 𝐥𝐯 𝐧𝐮 (𝐥𝐭 input) (plusSlotOfName X (𝐥𝐭 input))
        (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) (𝐘𝐤) g z (𝐫𝐤)) j =
        (𝐭𝐊).pos ((𝐭𝐊).length - 1 - j) := by
  by_cases hne : 𝐗𝐤 = []
  · intro j hj
    have htl : (𝐭𝐊).letters = (𝐗𝐤).map fun x => (𝐥) (dualLetter x) := frontOfNums_letters _ _
    have htlen : (𝐭𝐊).length = (𝐗𝐤).length := by
      have e := congrArg List.length htl
      simpa [TSel.letters] using e
    rw [htlen, hne] at hj
    exact absurd hj (Nat.not_lt_zero _)
  obtain ⟨hY, hpath, -⟩ := plusCrossWrap_block X S h hi hp' ho cuts hk hzk hne
  exact plusWrapBand_pos_true_at X S Cp₀ finite hcoupon h t words hpos hz hY hpath (by rw [hbit]) hold g hg
    (𝐫𝐤) (𝐂𝐤) (plusCrossWrap_kind_true X S h t hi hp' ho cuts hk hzk ρc hD)
    (plusCrossWrap_hcar_true X S h t hi hp' ho cuts hk hzk hbit)

end SymPlGH.Paper.Section14Record
