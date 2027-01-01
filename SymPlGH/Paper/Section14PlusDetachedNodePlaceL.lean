module

public import SymPlGH.Paper.Section14PlusDetachedNodePlace

/-!
# The place of a detached tree, with the label of `two` read at its leaf (Section 14.10, Lemma 14.47)

The variables of `D⁺` at a place of an expression are those of the expression (`PosAt.varLeaves_split`). At a place
of the expansion of a detached tree, the variable of the local tensor of `two` is the local tensor of the coupon of the
equality tensor of two legs (`Record.detNode_twoLeaf`). So the label `1` of `two` in both tuples follows from the label
`1` at every local tensor of that coupon in `D⁺` (`Record.detNode_placeL`, the place part of `Record.DetNodeFactsR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

/-! ## The variables at a place -/

theorem plusVarLeaves_length_nVars {n : ℕ} {S : CouponSignature n} (c : CExpr S) :
    (plusVarLeaves c).length = nVars c := by
  rw [nVars_eq_plusVarCount, plusVarCount_eq_length]

/-- **The variables of an expression at a place are those of the whole from the first variable of the place.** -/
theorem PosAt.varLeaves_split {n : ℕ} {S : CouponSignature n} {c d : CExpr S} {o i vb : ℕ} (h : PosAt c d o i vb) :
    ∃ l rest, plusVarLeaves c = l ++ plusVarLeaves d ++ rest ∧ l.length = vb := by
  induction h with
  | refl => exact ⟨[], [], by simp, rfl⟩
  | @compL f g _ _ _ _ ih | @tens_l f g _ _ _ _ ih =>
      obtain ⟨l, rest, he, hl⟩ := ih
      exact ⟨l, plusVarLeaves g ++ rest, by simp [he, plusVarLeaves], hl⟩
  | @compR f g _ _ _ _ ih | @tens_r f g _ _ _ _ ih =>
      obtain ⟨l, rest, he, hl⟩ := ih
      exact ⟨l ++ plusVarLeaves f, rest, by simp [he, plusVarLeaves], by simp [hl, plusVarLeaves_length_nVars]⟩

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

/-! ## The variable of `two` -/

/-- **The variable of the local tensor of `two` at a place of a detached tree** is the local tensor of its coupon. -/
theorem Record.detNode_twoLeaf {i o : ℕ} (hw : WrapNodeAt Cat K r i o) {t : RTree} {w : ℕ} {m : Letter} {l : List Item}
    {incl one tm : CExpr P.R.signature} {jt : ℕ} {k2 : Fin P.R.signature.coupons}
    (he : r.exprs[i]? = some (.detached t w)) (hsrc : (K.detached t r.program w).src = [m]) (hl : t.items = some l)
    (hI : Cat.occAt r.program (rleg) i 0 (Cat.inclusion (Cat.side m) m) (Cat.wl m)
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] = some incl)
    (hO : Cat.occAt r.program (rleg) i 1 (Cat.eqOne (Cat.side m)) [] [Cat.colourLetter (Cat.side m) false] = some one)
    (htm : Cat.treeMap r.program (rleg) i (Cat.side m) t 2 = some (tm, jt))
    (h2 : Cat.occAt r.program (rleg) i jt (Cat.eqTwo (Cat.side m))
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] =
        some (Cat.wrapOcc r.program (rleg i jt) k2
          [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] []))
    {iT vbT : ℕ} (hT : PosAt (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT) :
    (plusVarLeaves (Record.plusD Cat K r))[vbT + nVars incl + nVars one + nVars tm +
      nVars (Cat.readsAt r.program (rleg i jt) 0
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false])]? = some (.occ k2) := by
  obtain ⟨m', l', incl', one', tm', two', jt', hsrc', hl', hI', hO', htm', h2'', hx⟩ := Record.xAt_detached hw he
  rw [hsrc, List.cons.injEq] at hsrc'
  obtain ⟨rfl, -⟩ := hsrc'
  rw [hl, Option.some.injEq] at hl'
  subst hl'
  rw [hI, Option.some.injEq] at hI'
  rw [hO, Option.some.injEq] at hO'
  rw [htm, Option.some.injEq, Prod.mk.injEq] at htm'
  obtain ⟨rfl, rfl⟩ := htm'
  rw [h2, Option.some.injEq] at h2''
  subst hI' hO' h2''
  obtain ⟨lp, rest, hsplit, hlp⟩ := hT.varLeaves_split
  have hcl : plusVarLeaves (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [plusVarLeaves_length_nVars]; exact nVars_crossLeft Cat r.program _ _ _
  have hid : plusVarLeaves (Cat.idPorts r.program (Cat.ports r.program (dualItems l))) = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [plusVarLeaves_length_nVars]; exact nVars_idPorts Cat r.program _
  rw [hsplit, hx, ← hlp]
  simp only [detachedE, plusVarLeaves, PlusCatalogue.wrapOcc, hcl, hid, List.nil_append, List.append_nil,
    ← plusVarLeaves_length_nVars, List.append_assoc]
  simp [Nat.add_assoc]

/-! ## The place part -/

/-- **The slices of a detached tree in the two tuples**, with the label `1` of `two` read at its leaf in `D⁺`: as
`Record.detNode_place`, from the label `1` at every local tensor of the coupon of the equality tensor of two legs. -/
theorem Record.detNode_placeL (hact : ∀ t, act t 1 = 1)
    (hE : ∀ i t w, r.exprs[i]? = some (.detached t w) →
      ∀ o sub, ext i o sub = Record.detachedLetterEs Cat K r 𝐋 cands i o sub)
    (hext : ∀ base oT tag args x y, extMap base oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x)
    (hkeyed : ∀ vT vD : ℕ, (𝐤𝐓)[vT]? = kD[vD]? → ((𝐤𝐓)[vT]?).isSome → yT[vT]? = yD[vD]?)
    (htwoL : ∀ (v : ℕ) (k : Fin P.R.signature.coupons) (s : Bool),
      (plusVarLeaves (Record.plusD Cat K r))[v]? = some (.occ k) → Cat.eqTwo s = some k →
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
  have h2' := h2
  unfold PlusCatalogue.occAt at h2'
  obtain ⟨k2, hk2, rfl⟩ := Option.map_eq_some_iff.mp h2'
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
  obtain ⟨c₁, hc₁, hdc⟩ := htwoL _ k2 (Cat.side m)
    (Record.detNode_twoLeaf hw he hsrc hl hI hO htm h2 hT.posAt) hk2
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
