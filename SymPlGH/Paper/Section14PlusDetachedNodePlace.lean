module

public import SymPlGH.Paper.Section14PlusDetachedNodeShapes
public import SymPlGH.Paper.Section14PlusDetachedNodeStep
public import SymPlGH.Paper.Section14PlusDetachedNodeImgAt
public import SymPlGH.Paper.Section14PlusDetachedReaderInv
public import SymPlGH.Paper.Section14PlusDetachedReaderNode
public import SymPlGH.Paper.Section14PlusDetachedEqLink
public import SymPlGH.Paper.Section14PlusDetachedEqColour
public import SymPlGH.Paper.Section14PlusDiscReaderSeatK
public import SymPlGH.Paper.Section14PlusDiscFamilyVarDisc
public import SymPlGH.Paper.Section14PlusDiscKeySlice
public import SymPlGH.Paper.Section14PlusDiscLeavesKeyed
public import SymPlGH.Paper.Section14PlusDiscRotHalves
public import SymPlGH.Paper.Section14PlusRootSimFacts

/-!
# The place of a detached tree in both texts (Section 14.10, Lemma 14.47)

The keys of the expansion of a detached tree on the wire `m` are those of `incl`, `one`, the tree map and `two`, the keys
of its disc those of `incl`, `one`, `two` and the tree (`nodeTextKeys`, `nodeDiscKeys`). At a seat (`Record.SeatK`) the
variables of the expansion carry the keys of the node (`Record.TPart.all`), and the variables of the disc at the place of
the seat carry the keys of the disc. Every place of the disc in the disc of the root is the place of the seat: the entry
of the first letter of the expansion lies at the last local tensor of the disc, and the entries of the root being
pairwise apart, the two places read the same root entry, hence have the same first variable (`Record.detNode_keysD`).
Related variables have one value (`hkeyed`), so the slices of `incl`, `one` and the tree map agree in the two tuples, and
the variable of `two` carries the label `1` in both (`Record.detNode_place`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

/-! ## Keys at places -/

theorem keysAt_split {k A B : List PlusVarKey} {vb : ℕ} (h : KeysAt k vb (A ++ B)) :
    KeysAt k vb A ∧ KeysAt k (vb + A.length) B := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rw [h m (by simp; omega), List.getElem?_append_left hm]
  · rw [Nat.add_assoc, h (A.length + m) (by simp; omega), List.getElem?_append_right (by omega)]
    simp

/-- **The values at two places with the same keys agree**, related variables having one value. -/
theorem detSeg_of_keys {kT kD ks : List PlusVarKey} {d : ℕ} {yT yD : List (Fin d)} {vbT vbD n : ℕ}
    (hkeyed : ∀ vT vD : ℕ, kT[vT]? = kD[vD]? → (kT[vT]?).isSome → yT[vT]? = yD[vD]?)
    (hT : KeysAt kT vbT ks) (hD : KeysAt kD vbD ks) (hn : ks.length = n) :
    (yT.drop vbT).take n = (yD.drop vbD).take n := by
  apply List.ext_getElem?
  intro m
  simp only [List.getElem?_take, List.getElem?_drop]
  split_ifs with hm
  · have h1 := hT m (hn ▸ hm)
    have h2 := hD m (hn ▸ hm)
    refine hkeyed _ _ (h1.trans h2.symm) ?_
    rw [h1, List.getElem?_eq_getElem (hn ▸ hm)]
    rfl
  · rfl

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {cands : Bool → List Letter} {ext : ExtLetterEs} {Δr : Disc Letter (Section14Composite.Piece P)}
  {kD : List PlusVarKey} {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey}
  {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {yT yD : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐋" => Record.discLeg Cat K r
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term 𝐊)
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐭𝐜" => topCL code act 𝐈 𝐎
local notation "𝐄" => (Record.letterEs' Cat K r 𝐋 cands ext r.rootNode 0).1
local notation "𝐤𝐓" => Record.textKeys Cat K (rotTextKeys Cat r.program (r.exprLegs K)) r
local notation "𝐤𝐩" => Record.keyPartsAt Cat K cands r rotD

/-! ## The keys of a detached tree -/

/-- **The keys of the expansion and of the disc of a detached tree**: those of `incl`, `one`, the tree map and `two`, and
those of `incl`, `one`, `two` and the tree, as many as the variables of the four. -/
theorem Record.detNode_keys {i : ℕ} {t : RTree} {w : ℕ} {m : Letter} {incl one tm two : CExpr P.R.signature} {jt : ℕ}
    (he : r.exprs[i]? = some (.detached t w)) (hsrc : (K.detached t r.program w).src = [m])
    (hI : Cat.occAt r.program (rleg) i 0 (Cat.inclusion (Cat.side m) m) (Cat.wl m)
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] = some incl)
    (hO : Cat.occAt r.program (rleg) i 1 (Cat.eqOne (Cat.side m)) [] [Cat.colourLetter (Cat.side m) false] = some one)
    (htm : Cat.treeMap r.program (rleg) i (Cat.side m) t 2 = some (tm, jt))
    (h2 : Cat.occAt r.program (rleg) i jt (Cat.eqTwo (Cat.side m))
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] = some two) :
    ∃ A B Tk C : List PlusVarKey,
      Record.envTR Cat K r i = A ++ B ++ Tk ++ C ∧ (𝐤𝐩 i).disc = A ++ B ++ C ++ Tk ∧ (𝐤𝐩 i).body = (𝐤𝐩 i).disc ∧
      A.length = nVars incl ∧ B.length = nVars one ∧ Tk.length = nVars tm ∧ C.length = nVars two ∧
      C = occKeys (rleg) i jt [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hne : ∀ tR tL j k, ENode.detached t w ≠ .rotMap tR tL j k := by intro _ _ _ _ h; cases h
  have hleg : 𝐋 i = rleg i := by
    funext j o a; exact (runLeg_eq_discLeg_of_ne he hne j o a).symm
  have hjt : (treeKeys Cat (rleg) i (Cat.side m) t 2).2 = jt := by
    rw [treeKeys_snd]; exact (treeMap_snd_eq_localWords Cat r.program (rleg) i (Cat.side m) t 2 tm jt htm).symm
  obtain ⟨env, -, hkey⟩ := Record.envTR_node (Cat := Cat) (K := K) (r := r) hi
  rw [he'] at hkey
  simp only [nodeTextKeys, hsrc, detTopKeys, hjt] at hkey
  have hk := Record.keyPartsAt_eq (Cat := Cat) (K := K) (cands := cands) (r := r) (rotD := rotD) he
  simp only [nodeDiscKeys, hsrc, detTopKeys, KeyParts.ofDisc] at hk
  rw [occKeys_legs_congr i hleg, occKeys_legs_congr i hleg,
    treeKeys_legs_congr Cat i (Cat.side m) hleg, hjt, occKeys_legs_congr i hleg] at hk
  refine ⟨_, _, _, _, hkey, by rw [hk], by rw [hk], occAt_length_occKeys Cat r.program (rleg) i hI,
    occAt_length_occKeys Cat r.program (rleg) i hO, treeMap_length_keys Cat r.program (rleg) i (Cat.side m) t 2 tm jt htm,
    occAt_length_occKeys Cat r.program (rleg) i h2, rfl⟩

/-! ## The place of the disc -/

/-- **The letters of a detached tree have a positive bound.** -/
theorem Record.detNode_letterBound_pos {s : Bool} {Y : List (ℕ × Bool)} {incl one tm two : CExpr P.R.signature} :
    0 < letterBound 𝐖 (detachedE Cat r.program s Y incl one tm two) := by
  have h : 0 < letterBound 𝐖 (CExpr.identity (S := P.R.signature) (Cat.colourPort r.program s true)) := by
    simp [letterBound, leavesFrom, runSrc, runTgt, lettersAt, PlusCatalogue.colourPort,
      portWordAt_leafAddrD (Cat.colourLetter_mem s true)]
  unfold detachedE
  simp only [letterBound_comp, letterBound_tensor]
  omega

/-- **Every place of the disc of a detached tree carries the keys of its disc**, given one place that does (a seat):
the entry of the first letter of the expansion lies at the last local tensor of the disc; at both places it is moved to
a root entry with its key, the root entries are pairwise apart, so the two places read the same root entry, and the
weights before it in the two discs agree. -/
theorem Record.detNode_keysD
    (hE : ∀ i t w, r.exprs[i]? = some (.detached t w) →
      ∀ o sub, ext i o sub = Record.detachedLetterEs Cat K r 𝐋 cands i o sub)
    (hext : ∀ base oT tag args x y, extMap base oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x)
    {i o : ℕ} (hw : WrapNodeAt Cat K r i o) {t : RTree} {w : ℕ} {m : Letter} {l : List Item}
    {tm : CExpr P.R.signature} {jt : ℕ}
    (he : r.exprs[i]? = some (.detached t w)) (hsrc : (K.detached t r.program w).src = [m]) (hl : t.items = some l)
    (htm : Cat.treeMap r.program (rleg) i (Cat.side m) t 2 = some (tm, jt))
    {Pth₁ : List Step} {F₁ : Disc Letter (Section14Composite.Piece P)} {σ₁ : ℕ → ℕ} {E₁ : List LetterEntry}
    (hl₁ : Record.DLinkDisc Cat K r 𝐋 cands ext Δr i o Pth₁ F₁ σ₁ E₁)
    (hd₁ : Record.DSliceDisc Cat r Δr kD 𝐤𝐩 i Pth₁ F₁)
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r 𝐋 cands ext Δr i o Pth F σ E')
    {iD vbD : ℕ} (hD : PosAt (𝐜𝐃) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0) iD vbD) :
    KeysAt kD vbD (𝐤𝐩 i).disc := by
  obtain ⟨Δ, hΔ, hfam, hins, hroot⟩ := hlink
  obtain ⟨Δ₁, hΔ₁, hfam₁, hins₁, hroot₁⟩ := hl₁
  rw [hΔ, Option.some.injEq] at hΔ₁
  subst hΔ₁
  obtain ⟨m', l', incl', one', tm', two', jt', hsrc', hl', -, -, htm', -, hx⟩ := Record.xAt_detached hw he
  rw [hsrc, List.cons.injEq] at hsrc'
  obtain ⟨rfl, -⟩ := hsrc'
  rw [hl, Option.some.injEq] at hl'
  subst hl'
  rw [htm, Option.some.injEq, Prod.mk.injEq] at htm'
  obtain ⟨rfl, rfl⟩ := htm'
  obtain ⟨incl₀, one₀, two₀, dt, jd, -, -, -, -, hΔe⟩ := Record.detached_discEq he hsrc hΔ
  have hEs := (Record.letterEs'_detached (o := o) he (hE i t w he) hsrc hl hΔ).1
  -- the entry of the first letter of the expansion
  have himg : Record.detImgAt Cat K r i t m l Δ o (o, 0) = some ([Step.compL], 0, 0) := by
    unfold Record.detImgAt
    rw [detNodeImg_top Cat r.program (rleg) i m t (Record.gapPlan Cat K r) (Cat.ports r.program (dualItems l)) o htm
      (le_refl o) (by simp only; omega)]
    subst hΔe
    simp [Disc.term, Term.sub, isAtomB]
  have hmem : partL [Step.compL] o (.ext rotOneTag [0, 0, 0]) ∈
      (Record.letterEs' Cat K r 𝐋 cands ext i o).1 := by
    rw [hEs]
    have h := Record.detEntries_mem (Cat := Cat) (K := K) (r := r) (i := i) (o := o) (t := t) (m := m) (l := l)
      (Δ := Δ) (x := (o, 0)) (le_refl o) (by simp only; have := leafCount_pos (Record.xAt Cat K r i); omega)
      (by rw [hx]; exact Record.detNode_letterBound_pos) himg
    simpa using h
  have hat : (Δ.term 𝐊).sub ((partL [Step.compL] o (.ext rotOneTag [0, 0, 0])).1 ++
      (partL [Step.compL] o (.ext rotOneTag [0, 0, 0])).2.2.1) =
      some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl₀ one₀ two₀)) := by
    subst hΔe; simp [partL, Disc.term, Term.sub]
  have hcov : ∀ e0 : LetterEntry, e0.2.2.2 = (o, .ext rotOneTag [0, 0, 0]) → entryCovers extCov e0 (o, 0) := by
    intro e0 hk
    unfold entryCovers
    rw [hk]
    exact hext 0 o rotOneTag [0, 0, 0] (o, 0) _ (by rw [hmap1]; exact extMapOne_eq)
  obtain ⟨e', he', -, hwF, -, hk'⟩ := DiscInsE.atom_entry (wt := pieceVars (P := P))
    (pieceVars_cup Cat r.program) hins _ hmem rfl _ hat
  obtain ⟨e₁', he₁', -, hwF₁, -, hk₁'⟩ := DiscInsE.atom_entry (wt := pieceVars (P := P))
    (pieceVars_cup Cat r.program) hins₁ _ hmem rfl _ hat
  obtain ⟨e0, he0, hp0, -, hk0⟩ := hroot e' he'
  obtain ⟨e0₁, he0₁, hp0₁, -, hk0₁⟩ := hroot₁ e₁' he₁'
  have heq : e0 = e0₁ := eq_of_pairwise_apart hap he0 he0₁ (hcov _ (by rw [hk0, hk']; rfl))
    (hcov _ (by rw [hk0₁, hk₁']; rfl))
  subst heq
  -- the weights before the entry
  have hFt := FamDiscAt.sub (K := 𝐊) hfam
  have hFt₁ := FamDiscAt.sub (K := 𝐊) hfam₁
  have hw₀ : Term.wpre (pieceVars (P := P)) (Δr.term 𝐊) Pth =
      Term.wpre (pieceVars (P := P)) (Δr.term 𝐊) Pth₁ := by
    have h1 := Term.wpre_append (wt := pieceVars (P := P)) _ _ (e'.1 ++ e'.2.2.1) _ hFt
    have h2 := Term.wpre_append (wt := pieceVars (P := P)) _ _ (e₁'.1 ++ e₁'.2.2.1) _ hFt₁
    rw [← hp0, hp0₁, h2, hwF, hwF₁] at h1
    omega
  obtain ⟨i1, hp1⟩ := posAt_flatten_sub Cat r.program hFt
  obtain ⟨i2, hp2⟩ := posAt_flatten_sub Cat r.program hFt₁
  rw [hD.vb_eq_of_leaf hp1 rfl, hw₀]
  exact hd₁ i2 _ hp2

/-! ## The place part -/

/-- **The slices of a detached tree in the two tuples**: at every place of its expansion in `D⁺` and every place of its
disc in the disc of the root, the variables of `incl`, `one` and the tree map carry one value in the two tuples, and the
variable of `two` carries the label `1` in both (the place part of `Record.DetNodeFactsR`). -/
theorem Record.detNode_place (hact : ∀ t, act t 1 = 1)
    (hE : ∀ i t w, r.exprs[i]? = some (.detached t w) →
      ∀ o sub, ext i o sub = Record.detachedLetterEs Cat K r 𝐋 cands i o sub)
    (hext : ∀ base oT tag args x y, extMap base oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x)
    (hkeyed : ∀ vT vD : ℕ, (𝐤𝐓)[vT]? = kD[vD]? → ((𝐤𝐓)[vT]?).isSome → yT[vT]? = yD[vD]?)
    (htwo : ∀ (i : ℕ) (t : RTree) (w : ℕ) (m : Letter) (tm : CExpr P.R.signature) (jt v : ℕ),
      r.exprs[i]? = some (.detached t w) → (K.detached t r.program w).src = [m] →
      Cat.treeMap r.program (rleg) i (Cat.side m) t 2 = some (tm, jt) → (𝐤𝐓)[v]? = some (.occ i jt) →
      ∃ c, yT[v]? = some c ∧ Expr.decodePerm code c = some 1)
    {i o : ℕ} (hw : WrapNodeAt Cat K r i o) (hs : Record.SeatK Cat K r cands ext Δr kD rotD i o) :
    ∀ (t : RTree) (w : ℕ) (m : Letter) (l : List Item) (incl one tm two : CExpr P.R.signature) (jt : ℕ),
      r.exprs[i]? = some (.detached t w) → (K.detached t r.program w).src = [m] → t.items = some l →
      Cat.occAt r.program (rleg) i 0 (Cat.inclusion (Cat.side m) m) (Cat.wl m)
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] = some incl →
      Cat.occAt r.program (rleg) i 1 (Cat.eqOne (Cat.side m)) [] [Cat.colourLetter (Cat.side m) false] = some one →
      Cat.treeMap r.program (rleg) i (Cat.side m) t 2 = some (tm, jt) →
      Cat.occAt r.program (rleg) i jt (Cat.eqTwo (Cat.side m))
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] = some two →
      (∀ iT vbT lT, PosAtL 𝐎 1 (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT lT →
        ∀ Pth F σ E', Record.DLinkDisc Cat K r 𝐋 cands ext Δr i o Pth F σ E' →
        ∀ iD vbD lD, PosAtL 𝐎 1 (𝐜𝐃) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0) iD vbD lD →
          (yT.drop vbT).take (nVars incl) = (yD.drop vbD).take (nVars incl) ∧
          (yT.drop (vbT + nVars incl)).take (nVars one) = (yD.drop (vbD + nVars incl)).take (nVars one) ∧
          (yT.drop (vbT + nVars incl + nVars one)).take (nVars tm) =
            (yD.drop (vbD + nVars incl + nVars one + nVars two)).take (nVars tm) ∧
          (∀ ρ, 𝐭𝐜 two ((yT.drop (vbT + nVars incl + nVars one + nVars tm)).take (nVars two)) ρ = 1) ∧
          (∀ ρ, 𝐭𝐜 two ((yD.drop (vbD + nVars incl + nVars one)).take (nVars two)) ρ = 1)) := by
  intro t w m l incl one tm two jt he hsrc hl hI hO htm h2 iT vbT lT hT Pth F σ E' hlink iD vbD lD hD
  obtain ⟨A, B, Tk, C, hkT, hkD, hkb, hA, hB, hTk, hC, hCe⟩ :=
    Record.detNode_keys (cands := cands) (rotD := rotD) he hsrc hI hO htm h2
  -- a seat of the disc
  have hseat : ∃ Pth₁ F₁ σ₁ E₁, Record.DLinkDisc Cat K r 𝐋 cands ext Δr i o Pth₁ F₁ σ₁ E₁ ∧
      Record.DSliceDisc Cat r Δr kD 𝐤𝐩 i Pth₁ F₁ := by
    obtain ⟨Δ, hΔ, -⟩ := hlink
    rcases hs.1 with hs1 | hnv
    · obtain ⟨m', hsrc', hdd⟩ := Record.partsAt'_detached_disc he hΔ
      have hP : Record.partsAt' Cat 𝐋 cands K r i = discParts Δ := by
        rw [Record.partsAt'_detached Cat K r 𝐋 cands he, hsrc']
        simp only [hdd]
      have hb := (Record.letterEs'_detached (o := o) he (hE i t w he) hsrc hl hΔ)
      exact hs1.of_discParts hP (by rw [hb.1, hb.2]) hkb
    · exfalso
      obtain ⟨c, hc, -⟩ := hw
      have hcnt := Record.envTR_count hc
      rw [← Record.xAt_of_plusAt hc] at hcnt
      have h0 : nVars (Record.xAt Cat K r i) = 0 := by simp only [nVars, hnv, List.length_nil]
      rw [h0, hkT, hCe] at hcnt
      simp [occKeys] at hcnt
  obtain ⟨Pth₁, F₁, σ₁, E₁, hl₁, hd₁⟩ := hseat
  have hKD := Record.detNode_keysD hE hext hap hmap1 hw he hsrc hl htm hl₁ hd₁ hlink hD.posAt
  have hKT := Record.TPart.all hs.2 iT vbT hT.posAt
  unfold Record.TSlice at hKT
  rw [hkT] at hKT
  rw [hkD] at hKD
  obtain ⟨hT3, hTC⟩ := keysAt_split hKT
  obtain ⟨hT2, hTT⟩ := keysAt_split hT3
  obtain ⟨hTA, hTB⟩ := keysAt_split hT2
  obtain ⟨hD3, hDT⟩ := keysAt_split hKD
  obtain ⟨hD2, hDC⟩ := keysAt_split hD3
  obtain ⟨hDA, hDB⟩ := keysAt_split hD2
  simp only [List.length_append, hA, hB, hTk, hC, ← Nat.add_assoc] at hTB hTT hTC hDB hDC hDT
  -- the variable of `two`
  obtain ⟨k2, rfl⟩ := detWrapOcc_eq h2
  have hf : ∀ off w', OccFree (Cat.readsAt r.program (rleg i jt) off w') = true :=
    fun off w' => occFree_readsAt Cat r.program (rleg i jt) (fun o a => legPiece_stdLegS Cat r.program _ _ i jt o a) off w'
  have hn0 : (legKeysAt (rleg) i jt 0 [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false]).length =
      nVars (Cat.readsAt r.program (rleg i jt) 0
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false]) := by
    rw [length_legKeysAt Cat r.program (rleg) i jt, nVars_eq_varCount]
  have hCocc : C[nVars (Cat.readsAt r.program (rleg i jt) 0
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false])]? = some (.occ i jt) := by
    rw [hCe, ← hn0]; simp [occKeys]
  have hlt : nVars (Cat.readsAt r.program (rleg i jt) 0
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false]) < C.length := by
    rw [hCe, ← hn0]; simp [occKeys]
  set n0 := nVars (Cat.readsAt r.program (rleg i jt) 0
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false]) with hn0def
  have hkT0 := hTC n0 hlt
  have hkD0 := hDC n0 hlt
  rw [hCocc] at hkT0 hkD0
  obtain ⟨c₁, hc₁, hdc⟩ := htwo i t w m tm jt _ he hsrc htm hkT0
  have hyD : yD[vbD + nVars incl + nVars one + n0]? = some c₁ := by
    rw [← hc₁]
    exact (hkeyed _ _ (hkT0.trans hkD0.symm) (by rw [hkT0]; rfl)).symm
  have hlt2 : n0 < nVars (Cat.wrapOcc r.program (rleg i jt) k2
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] []) := by
    rw [← hC]; exact hlt
  refine ⟨detSeg_of_keys hkeyed hTA hDA hA, detSeg_of_keys hkeyed hTB hDB hB,
    detSeg_of_keys hkeyed hTT hDT hTk, fun ρ => ?_, fun ρ => ?_⟩
  · have hy : ((yT.drop (vbT + nVars incl + nVars one + nVars tm)).take (nVars (Cat.wrapOcc r.program (rleg i jt) k2
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [])))[n0]? = some c₁ := by
      rw [List.getElem?_take_of_lt hlt2, List.getElem?_drop]
      exact hc₁
    unfold PlusCatalogue.wrapOcc at hy ⊢
    exact topCL_forcedWrap code act 𝐈 𝐎 hact hdc _ _ k2 (hf 0 _) (hf _ _) _ hy ρ
  · have hy : ((yD.drop (vbD + nVars incl + nVars one)).take (nVars (Cat.wrapOcc r.program (rleg i jt) k2
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [])))[n0]? = some c₁ := by
      rw [List.getElem?_take_of_lt hlt2, List.getElem?_drop]
      exact hyD
    unfold PlusCatalogue.wrapOcc at hy ⊢
    exact topCL_forcedWrap code act 𝐈 𝐎 hact hdc _ _ k2 (hf 0 _) (hf _ _) _ hy ρ

end SymPlGH.Paper.Section14Record
