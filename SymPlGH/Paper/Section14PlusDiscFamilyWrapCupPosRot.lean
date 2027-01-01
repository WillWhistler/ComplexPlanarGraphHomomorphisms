module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPosIds

/-!
# Reader coordinates and source letters of a rotation in the compressed text
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.WalkTransport
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14RecordKit


section Lists

variable {A : Type} {P : A → ℕ → Prop}

private def rotAccept (P : A → ℕ → Prop) (xs : List A) (js : List ℕ) : Prop :=
  ∀ (i : ℕ) x j, xs[i]? = some x → js[i]? = some j → P x j

private theorem rotAccept_append {L R : List A} {F G : List ℕ} (hl : L.length = F.length) :
    rotAccept P (L ++ R) (F ++ G) ↔ rotAccept P L F ∧ rotAccept P R G := by
  constructor
  · intro h
    constructor
    · intro i x j hx hj
      exact h i x j (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1])
        (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1])
    · intro i x j hx hj
      exact h (L.length + i) x j (by rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left])
        (by rwa [List.getElem?_append_right (by omega), ← hl, Nat.add_sub_cancel_left])
  · rintro ⟨h,h'⟩ i x j hx hj
    by_cases hi : i < L.length
    · rw [List.getElem?_append_left hi] at hx
      rw [List.getElem?_append_left (by omega)] at hj
      exact h i x j hx hj
    · rw [List.getElem?_append_right (by omega)] at hx
      rw [List.getElem?_append_right (by omega), ← hl] at hj
      exact h' _ x j hx hj

private theorem rotAccept_pair {L M R : List A} {F G : List ℕ}
    (hL : L.length ≤ F.length) (hM : M.length = G.length)
    (hf : rotAccept P (L ++ R) F) (hg : rotAccept P M G) :
    rotAccept P (L ++ (M ++ R)) (pairFront L.length F G) := by
  have he : L.length = (F.take L.length).length := by rw [List.length_take, min_eq_left hL]
  have hh := (rotAccept_append (R := R) (G := F.drop L.length) (P := P) he).mp
    (by rwa [List.take_append_drop])
  exact (rotAccept_append he).mpr ⟨hh.1, (rotAccept_append hM).mpr ⟨hg,hh.2⟩⟩

end Lists


section Local

variable {L : ExactFieldPresentation} {R RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inp outp : CExpr R.signature → H) (X : CompressedExpansion R.signature) (W : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (ρ : H) (c : CExpr R.signature) (y : List (Fin d))
  (cu : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tab : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

set_option quotPrecheck false
set_option hygiene false

local notation "𝐦" => WireMove T code act inp outp X W passes ρ c y
local notation "𝐛" => WireBands T code act inp outp X W passes ρ c y
local notation "𝐟" => FeedsTurn T code act inp outp X W passes ρ c y
local notation "𝐰𝐜" => wordCoords W X (turnCoords X cu W)
local notation "𝐭𝐥" => turnLetters X W cu tab
local notation "𝐧𝐭" => nTurns X W cu

def rotPosAt (w : CExpr R.signature) (o : ℕ) (x : ℕ × ℕ) (j : ℕ) : Prop :=
  𝐟 (fun b u => ∃ m, (𝐰𝐜 w)[m]? = some u ∧ ∀ tb, (b, tb + m) ∈ 𝐭𝐥 w tb o) x j

local notation "𝐏" => rotPosAt T code act inp outp X W passes ρ c y cu tab

variable {T code act inp outp X W passes ρ c y cu tab} {l w r f g : CExpr R.signature}
  {o i j vb : ℕ} {x x' : ℕ × ℕ} {h : H}

theorem rotPosAt.right (ha : 𝐦 x x' 1) (hp : 𝐏 g (o + leafCount f) x' j) :
    𝐏 (.comp f g) o x (j + (1 + arityC W X f)) := by
  obtain ⟨b, hxb, m, hw, ht⟩ := hp
  refine ⟨b, by simpa only [one_mul] using ha.trans hxb, (𝐰𝐜 f).length + m, ?_, ?_⟩
  · rw [wordCoords, List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
      List.getElem?_map, hw]
    rfl
  · intro tb
    rw [turnLetters, ← Nat.add_assoc]
    exact List.mem_append_right _ (ht _)

theorem rotPosAt.middle (hp : 𝐏 w (o + leafCount l) x j) :
    𝐏 (.comp (.tensor l (.tensor w r)) g) o x (j + (arityC W X l + 3)) := by
  obtain ⟨b, hxb, m, hw, ht⟩ := hp
  refine ⟨b, hxb, (𝐰𝐜 l).length + m, ?_, ?_⟩
  · simp only [wordCoords]
    have hm := (List.getElem?_eq_some_iff.mp hw).1
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_map,
      List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_append_left (by simpa using hm), List.getElem?_map, hw]
    simp only [Option.map_some]
    congr 1
    omega
  · intro tb
    simp only [turnLetters, List.mem_append, ← Nat.add_assoc]
    exact .inl (.inr (.inl (ht _)))

theorem rotPosAt.cap (q : ℕ × Bool)
    (hx : ((runSrc W (.cap (S := R.signature) q) o).map Prod.fst)[i]? = some x)
    (hj : (𝐰𝐜 (.cap q))[i]? = some j) : 𝐏 (.cap q) o x j := by
  refine ⟨x, WireMove.refl x, i, hj, ?_⟩
  rw [List.getElem?_map, Option.map_eq_some_iff] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  intro tb
  rw [turnLetters]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hv).1,
    by rw [List.getD_eq_getElem?_getD, hv]; rfl⟩

theorem rotPosAt.inText {p : List Step} {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}
    (hp : compressedSub c p = some (.comp f (.tensor l (.tensor w r))))
    (he : CExpr.expandVars X W c = some (E,ps))
    (ha : 𝐏 w (compressedBase c p 0 + leafCount f + leafCount l) x j) :
    𝐟 (fun b u => ∃ m, (𝐰𝐜 c)[m]? = some u ∧ (b,m) ∈ 𝐭𝐥 c 0 0)
      x (j + (subArity E.2.2 (p ++ [.compL]) + arityC W X l + 3 + offAt E.2.2 p)) := by
  obtain ⟨b,hb,m,hw,ht⟩ := ha
  exact ⟨b,hb,_,compressedPair_wordCoord hp he hw,compressedPair_turnLetter hp ht⟩

private theorem rotAccept_layer (hact : ∀ t, act t 1 = 1) (q : ℕ × Bool)
    (hb : 𝐛 h (.comp (.tensor l (.tensor (.cap q) r)) g) o vb)
    (hfree : OccFree g = true) {G : List ℕ}
    (hl : runSrc W l o = runTgt W l o)
    (hr : runSrc W r (o + leafCount l + 1) = runTgt W r (o + leafCount l + 1))
    (hlen : (runSrc W l o).length ≤ G.length)
    (hu : (runSrc W (.cap (S := R.signature) q) (o + leafCount l)).length = (𝐰𝐜 (.cap q)).length)
    (hlen' : (runSrc W g (o + leafCount (.tensor l (.tensor (.cap q) r)))).length = G.length)
    (hg : rotAccept (𝐏 g (o + leafCount (.tensor l (.tensor (.cap q) r))))
      ((runSrc W g (o + leafCount (.tensor l (.tensor (.cap q) r)))).map Prod.fst) G) :
    let e := CExpr.tensor l (.tensor (.cap q) r)
    rotAccept (𝐏 (.comp e g) o) ((runSrc W (.comp e g) o).map Prod.fst)
      (pairFront (runSrc W l o).length (G.map (· + (1 + arityC W X e)))
        ((𝐰𝐜 (.cap q)).map (· + (arityC W X l + 3)))) := by
  let e := CExpr.tensor l (.tensor (.cap q) r)
  let A := (runSrc W l o).map Prod.fst
  let B := (runSrc W r (o + leafCount l + 1)).map Prod.fst
  let M := (runSrc W (.cap (S := R.signature) q) (o + leafCount l)).map Prod.fst
  have hs : (runSrc W (.comp e g) o).map Prod.fst = A ++ (M ++ B) := by
    simp only [A, M, B, e, runSrc, leafCount, List.map_append]
  have ht : (runTgt W e o).map Prod.fst = A ++ B := by
    simp only [A, B, e, runTgt, leafCount, List.map_append, List.nil_append, hl, hr]
  dsimp only
  rw [hs, show (runSrc W l o).length = A.length by simp only [A, List.length_map]]
  refine rotAccept_pair ?_ ?_ ?_ ?_
  · simpa only [A, List.length_map] using hlen
  · simpa only [M, List.length_map] using hu
  · intro i a j ha hj
    rw [List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨j, hj, rfl⟩ := hj
    have hi : i < ((runSrc W g (o + leafCount e)).map Prod.fst).length := by
      rw [List.length_map, hlen']
      exact (List.getElem?_eq_some_iff.mp hj).1
    have hm := List.getElem?_eq_getElem hi
    exact rotPosAt.right (hb.free hact hfree (by rwa [ht]) hm) (hg i _ j hm hj)
  · intro i a j ha hj
    rw [List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨j, hj, rfl⟩ := hj
    exact rotPosAt.middle (rotPosAt.cap q ha hj)

end Local

section Rotation

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
    (hd : ∀ a, P.X.letterOf (dualLetter a) = P.R.dual (P.X.letterOf a))
    (hc : ∀ w, P.X.cap w = some (readCap P.X.letterOf (letterCapOf P.X.letterOf hd) w))
    (tab : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
    {RT : RecordDatum P.L} {H : Type} [Group H]
    (T : LiftedLetters RT P.R.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
    (inp outp : CExpr P.R.signature → H)
    (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (ρ : H) (y : List (Fin d))
    (hact : ∀ a, act a 1 = 1)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐜𝐮" => letterCupOf (R := P.R) P.X.letterOf hd
local notation "𝐩𝐚𝐫" => WireBands T code act inp outp P.X (𝐖) passes ρ c y
local notation "𝐭𝐮𝐫𝐧" => FeedsTurn T code act inp outp P.X (𝐖) passes ρ c y
local notation "𝐰𝐜" => wordCoords (𝐖) P.X (turnCoords P.X (𝐜𝐮) (𝐖))
local notation "𝐭𝐥" => turnLetters P.X (𝐖) (𝐜𝐮) tab
local notation "𝐏𝐭" => rotPosAt T code act inp outp P.X (𝐖) passes ρ c y (𝐜𝐮) tab

local notation "rotW" => Cat.capPorts ws
local notation "rotJ" => rotCoords P.R P.X.letterOf hd

variable {c : CExpr P.R.signature}

include hc in
theorem rotPos_len (Z : Word) (hz : Cat.Listed Z) (o : ℕ) :
    (runSrc 𝐖 (rotW (Section14Composite.leafPorts Cat ws Z)) o).length = (rotJ Z).length := by
  obtain ⟨ps, he⟩ := expandVars_capPorts_leaf Cat ws hd hc Z hz
  have ht : CExpr.Typed P.X 𝐖 (rotW (Section14Composite.leafPorts Cat ws Z)) (rotWord P.R P.X.letterOf Z) [] := ⟨_,ps,he⟩
  have lt := (typed_lengths _ o ht).1
  rw [lt, rotWord_eq, length_rotCoords]
  simp [WordNode.dualWord, two_mul]

include hc in
private theorem rotPos_entry (x : Letter) (Z : Word) (hx : x ∈ Cat.letters) (hz : Cat.Listed Z) (o : ℕ) :
    let q := (Cat.leafAddr ws x, false)
    let l := Cat.idPorts ws (dualPorts (Section14Composite.leafPorts Cat ws Z))
    let r := Cat.idPorts ws (Section14Composite.leafPorts Cat ws Z)
    let u := (WordNode.dualWord Z).map P.X.letterOf
    let v := Z.map P.X.letterOf
    let f := CExpr.tensor l (.tensor (.cap q) r)
    (runSrc 𝐖 l o).length = (WordNode.dualWord Z).length ∧
    arityC 𝐖 P.X l = Expr.arity (leafIdent P.R.signature u) ∧
    arityC 𝐖 P.X f = Expr.arity (Expr.tensor (leafIdent P.R.signature u)
      (Expr.tensor (readCap P.X.letterOf (letterCapOf P.X.letterOf hd) [x]) (leafIdent P.R.signature v))) := by
  have h1 := expandVars_idPorts_dualLeaves Cat ws Z.reverse (fun a h => hz a (List.mem_reverse.mp h))
  rw [← dualPorts_leafPorts, reverse_map_dualLetter] at h1
  have h3 : CExpr.expandVars P.X (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws Z)) = _ :=
    expandVars_flatten_ident Cat ws Z hz
  have hf := expandVars_tensor_of_parts h1 (expandVars_tensor_of_parts (expandVars_cap_leaf Cat ws hd hc x hx) h3)
  refine ⟨?_, arityC_eq 𝐖 h1, arityC_eq 𝐖 hf⟩
  have ht : CExpr.Typed P.X 𝐖 (Cat.idPorts ws (dualPorts (Section14Composite.leafPorts Cat ws Z)))
      ((WordNode.dualWord Z).map P.X.letterOf) ((WordNode.dualWord Z).map P.X.letterOf) := ⟨_, [], h1⟩
  rw [(typed_lengths _ o ht).1, List.length_map]

include hc in
private theorem rotPos_wc (q : ℕ × Bool) (o : ℕ) :
    (runSrc 𝐖 (.cap (S := P.R.signature) q) o).length = (𝐰𝐜 (.cap q)).length := by
  rw [capPos_close Cat ws hd hc q, List.length_map, capPos_close_len Cat ws q o]

include hc in
private theorem rotPos_first (x : Letter) (hx : x ∈ Cat.letters) :
    𝐰𝐜 (.cap (Cat.leafAddr ws x, false)) =
      (readsSlots ((WordNode.dualWord [x] ++ [x]).map P.X.letterOf)).map (· + 1) := by
  rw [capPos_close Cat ws hd hc, show portWordAt 𝐖 (Cat.leafAddr ws x, false) = [x] by
    simp [portWordAt, Cat.word_leafAddr ws x hx]]

private theorem rotPos_one_shift (xs : List ℕ) (n : ℕ) :
    (xs.map (· + 1)).map (· + (n + 3)) = xs.map (· + (n + 4)) := by
  rw [List.map_map]
  congr 1
  funext j
  simp only [Function.comp_apply]
  omega

set_option maxHeartbeats 1300000 in
include hc hact in
private theorem rotPos_all : ∀ (Z : Word), Cat.Listed Z → ∀ (h : H) (o vb : ℕ),
    𝐩𝐚𝐫 h (rotW (Section14Composite.leafPorts Cat ws Z)) o vb →
    rotAccept (𝐏𝐭 (rotW (Section14Composite.leafPorts Cat ws Z)) o)
      ((runSrc 𝐖 (rotW (Section14Composite.leafPorts Cat ws Z)) o).map Prod.fst) (rotJ Z)
  | [], _, _, _, _, _ => by
    intro i a j ha hj
    simp [rotCoords] at hj
  | [x], hz, h, o, vb, hb => by
    intro i a j ha hj
    rw [rotCoords, ← rotPos_first Cat ws hd hc x (hz x (by simp))] at hj
    exact rotPosAt.cap (Cat.leafAddr ws x, false) ha hj
  | x :: z :: Z, hz, h, o, vb, hb => by
    let q := (Cat.leafAddr ws x, false)
    let l := Cat.idPorts ws (dualPorts (Section14Composite.leafPorts Cat ws (z :: Z)))
    let r := Cat.idPorts ws (Section14Composite.leafPorts Cat ws (z :: Z))
    let f := CExpr.tensor l (.tensor (.cap q) r)
    let g := rotW (Section14Composite.leafPorts Cat ws (z :: Z))
    have hx := hz x (by simp)
    have hZ : Cat.Listed (z :: Z) := fun a h => hz a (List.mem_cons_of_mem _ h)
    change 𝐩𝐚𝐫 h (.comp f g) o vb at hb
    have ih := rotPos_all (z :: Z) hZ h (o + leafCount f) (vb + nVars f) hb.comp_right
    obtain ⟨h1,h2,h3⟩ := rotPos_entry Cat ws hd hc x (z :: Z) hx hZ o
    have he : (runSrc 𝐖 l o).length ≤ (rotJ (z :: Z)).length := by
      rw [h1, length_rotCoords]
      simp only [WordNode.dualWord, List.length_reverse, List.length_map]
      omega
    have ht := rotAccept_layer (l := l) (r := r) (g := g) hact q hb
      (rotPos_capFree Cat ws _) (rotPos_ends Cat ws _ _) (rotPos_ends Cat ws _ _) he
      (rotPos_wc Cat ws hd hc q _) (rotPos_len Cat ws hd hc _ hZ _) ih
    dsimp only [l,r,f,q] at ht
    rw [h1, h2, h3, rotPos_first Cat ws hd hc x hx, rotPos_one_shift] at ht
    rw [rotCoords]
    exact ht

local notation "𝕂" => plusKinds Cat ws
local notation "𝔽" => flatten Cat ws

include hc hact in
private theorem rotPos_cover {Z : Disc Letter (Section14Composite.Piece P)}
    {Lw Y Rw : Word} {a : Section14Composite.Piece P} {p : List Step}
    {E : Σ u v, OExpr P.R.signature u v}
    (hl : Cat.Listed Lw)
    (hshape : (∃ q, a.expr = CExpr.cap q) ∨
      ((∀ q, a.expr ≠ CExpr.cap q) ∧ a.expr = Cat.capPorts ws
        (Section14Composite.leafPorts Cat ws (WordNode.dualWord Y)) ∧ Cat.Listed (WordNode.dualWord Y)))
    {o vb : ℕ} {h : H} (hb : 𝐩𝐚𝐫 h a.expr o vb) :
    ∃ js, plusCapV Cat ws hd E.2.2 p (.pairing Z Lw Y Rw a) =
        js.map (· + (subArity E.2.2 (p ++ [.compL]) + arityC 𝐖 P.X (𝔽 (.ident Lw)) + 3 + offAt E.2.2 p)) ∧
      (runSrc 𝐖 a.expr o).length = js.length ∧
      rotAccept (𝐏𝐭 a.expr o) ((runSrc 𝐖 a.expr o).map Prod.fst) js := by
  have har : arityC 𝐖 P.X (𝔽 (.ident Lw)) = Expr.arity (leafIdent P.R.signature (Lw.map P.X.letterOf)) :=
    arityC_eq 𝐖 (expandVars_flatten_ident Cat ws Lw hl)
  rcases hshape with ⟨q,hq⟩ | ⟨hq,hr,hY⟩
  · refine ⟨𝐰𝐜 (.cap q), ?_, ?_, ?_⟩
    · simp only [plusCapV, hq, capPos_close Cat ws hd hc, har, List.map_map]
      congr 1
      funext j
      simp only [Function.comp_apply]
      omega
    · rw [hq]
      exact rotPos_wc Cat ws hd hc q o
    · rw [hq]
      exact fun _ _ _ hi hj => rotPosAt.cap q hi hj
  · refine ⟨rotJ (WordNode.dualWord Y), ?_, ?_, ?_⟩
    · rw [har, plusCapV]
      split
      · rename_i q he
        exact (hq q he).elim
      · rfl
    · rw [hr]
      exact rotPos_len Cat ws hd hc _ hY o
    · rw [hr] at hb ⊢
      exact rotPos_all Cat ws hd hc tab T code act inp outp passes ρ y hact _ hY h o vb hb

set_option maxHeartbeats 1500000 in
include hc hact in
/-- Every source letter of the cap block in a pairing reaches the reader of
its prescribed front coordinate, in the entire compressed text and with move one.
In a rotation this includes the bands through the enclosing identities. -/
theorem compressedCap_feeds {Z : Disc Letter (Section14Composite.Piece P)}
    {Lw Y Rw : Word} {a : Section14Composite.Piece P} {p : List Step}
    {E : Σ u v, OExpr P.R.signature u v} {ps : List ℕ}
    (hp : compressedSub c p = some (𝔽 ((Disc.pairing Z Lw Y Rw a).term 𝕂)))
    (he : CExpr.expandVars P.X 𝐖 c = some (E, ps))
    (hl : Cat.Listed Lw)
    (hshape : (∃ q, a.expr = CExpr.cap q) ∨
      ((∀ q, a.expr ≠ CExpr.cap q) ∧ a.expr = Cat.capPorts ws
        (Section14Composite.leafPorts Cat ws (WordNode.dualWord Y)) ∧ Cat.Listed (WordNode.dualWord Y))) :
    let o := compressedBase c p 0 + leafCount (𝔽 (Z.term 𝕂)) + leafCount (𝔽 (.ident Lw))
    let vs := runSrc 𝐖 a.expr o
    let js := plusCapV Cat ws hd E.2.2 p (.pairing Z Lw Y Rw a)
    vs.length = js.length ∧ ∀ (i : ℕ) x, (vs.map Prod.fst)[i]? = some x →
      𝐭𝐮𝐫𝐧 (fun b j => ∃ m, (𝐰𝐜 c)[m]? = some j ∧ (b,m) ∈ 𝐭𝐥 c 0 0) x (js.getD i 0) := by
  let f := 𝔽 (Z.term 𝕂)
  let l := 𝔽 (.ident Lw)
  let r := 𝔽 (.ident Rw)
  let o := compressedBase c p 0 + leafCount f + leafCount l
  change compressedSub c p = some (.comp f (.tensor l (.tensor a.expr r))) at hp
  have h₀ : 𝐩𝐚𝐫 ρ c 0 0 := WireBands.root T code act inp outp P.X 𝐖 passes ρ c y
  have hb := (h₀.subAt hp).comp_right.tensor_right.tensor_left
  obtain ⟨js, heq, hlen, ht⟩ := rotPos_cover Cat ws hd hc tab T code act inp outp passes ρ y hact
    (Z := Z) (E := E) (p := p) (Rw := Rw) hl hshape hb
  dsimp only
  rw [heq, List.length_map]
  refine ⟨hlen, ?_⟩
  intro i x hx
  have hi : i < js.length := by
    rw [← hlen]
    simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp hx).1
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  exact rotPosAt.inText hp he (ht _ _ _ hx (List.getElem?_eq_getElem hi))

end Rotation


end SymPlGH.Paper.Section14Record
