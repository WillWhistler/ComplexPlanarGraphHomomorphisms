module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapFoldTrack
public import SymPlGH.Evaluation.Odd.Record.JoinTreeFold
public import SymPlGH.Evaluation.Odd.Record.CombStaticBounds

/-!
# The cap of the fold along a track of coefficient values

Lemma 15.24.

A track whose leaves have coefficients that are products of two coefficient values, whose joins have coefficient
values, and whose nodes carry at most `kmax` vectors (`VTrack.Coeffs`) gives a tree with keys whose nodes have the
facts of `GoodNode` (`good_foldOfTrack`). Every value of the tree of the fold along such a track then has the bounds of
`ValBounds` at its number of leaves (`evals_jvOfTrack`), so the fold has the cap `K (n + 1)^K`, `K` fixed by `kmax`,
the class type and the bound of the class codes (`exists_cap_jvOfTrack`), and the capped fold over its reversed
entries returns its root (`exists_boundedFold_jvOfTrack`). The track of the ambient vectors of one label is such a track
with one vector at every node (`coeffs_ambTrack`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open RecordDatum JoinCore JoinProg
open SymPlGH.Evaluation.Odd.Record.Height
open scoped BigOperators

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

namespace VTrack

/-- **A track of coefficient values with at most `kmax` vectors at every node**: the coefficients of its leaves are
products of two coefficient values, those of its joins are coefficient values. -/
def Coeffs (kmax : ℕ) : ∀ {t : ITree V.pieces}, V.VTrack t → Prop
  | _, .leaf _ k A => k ≤ kmax ∧ ∀ e q, ∃ x ∈ R.coeffVals laws, ∃ y ∈ R.coeffVals laws, A e q = x * y
  | _, .node a b k κ => Coeffs kmax a ∧ Coeffs kmax b ∧ k ≤ kmax ∧ ∀ i b₁ b₂, κ i b₁ b₂ ∈ R.coeffVals laws

end VTrack

/-- **The track of the ambient vectors of one label has coefficient values and one vector at every node.** -/
theorem coeffs_ambTrack (ℓ : List (ℕ × ℕ)) : ∀ (t : ITree V.pieces) (off : ℕ), (V.ambTrack [ℓ] t off).Coeffs 1
  | .leaf U, off => ⟨le_rfl, fun e q => ⟨1, R.one_mem_coeffVals laws, _,
      ambLeafCoeff_mem U (([ℓ].getD e []).drop off) q, (one_mul _).symm⟩⟩
  | .node l r, off => ⟨coeffs_ambTrack ℓ l off, coeffs_ambTrack ℓ r (off + l.word.length), le_rfl,
      fun i c₁ c₂ => by
        show (if c₁ = i ∧ c₂ = i then (1 : L.K) else 0) ∈ R.coeffVals laws
        split_ifs
        · exact R.one_mem_coeffVals laws
        · exact R.zero_mem_coeffVals laws⟩

end VerShared

namespace VerificationData

open VerShared (classAverageOp opCoords)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

section Nodes

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

end Nodes
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
section Nodes
variable {M : ℕ} (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- **The letters of the left half of a join.** -/
theorem classLetters_left {C : Type} (G : ℕ → C) (letterOf : C → Option (Fin V.pieces)) (s : ℕ)
    (l r : ITree V.pieces)
    (hlet : ∀ q (hq : q < (ITree.node l r).word.length), letterOf (G (s + q)) = some (ITree.node l r).word[q]) :
    ∀ q (hq : q < l.word.length), letterOf (G (s + q)) = some l.word[q] := fun q hq => by
  have hq' : q < (l.word ++ r.word).length := by rw [List.length_append]; omega
  have h := hlet q hq'
  have e : (l.word ++ r.word)[q]'hq' = l.word[q] := List.getElem_append_left hq
  exact h.trans (congrArg some e)

end Nodes
end VerShared

namespace VerificationData
open VerShared (classLetters_drop classLetters_left cls_of_letters exists_posVec_bound leaves_length_node)

open VerShared (classAverageOp opCoords)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Nodes
variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- **The tree with keys along a track of coefficient values has the facts of `GoodNode`** at every node, when its
word is live at its member. -/
theorem good_foldOfTrack (hlt : Fam.LiveTransports) (hstep : Fam.Stepwise) (hM : ∀ i, (V.memberOf Fam i).ActMul)
    (hM0 : 0 < M) {C : Type}
    [Fintype C] [DecidableEq C] (G : ℕ → C) (code : C → ℕ) (hcode : Function.Injective code)
    (letterOf : C → Option (Fin V.pieces)) (hgcd : gc = code ∘ G) {D₀ B₀ Tw E kmax Dκ Bκ Dv Bv dmax : ℕ}
    (hdmax : ∀ a, R.letterDim a ≤ dmax)
    (hall : ∀ t : ITree V.pieces, t.SmallLeaves → ∀ X ∈ V.allKeysOf Fam eι t, KeyBounded D₀ B₀ Tw t.leaves.length X)
    (hκ : ∀ x ∈ R.coeffVals laws, (recPres L).CoordinateBound Dκ Bκ x) (hκ0 : 0 < Dκ)
    (hv : ∀ (U : List (Fin V.pieces)) q, MatBound (recPres L) Dv Bv (V.posVec U q)) (hv0 : 0 < Dv)
    (hEl : Dκ * Dκ * sDen (recPres L) * Dv * sDen (recPres L) ≤ E)
    (hEl' : R.dimMax dmax * ((recPres L).dimension * (recPres L).dimension * ((recPres L).dimension *
      (recPres L).dimension * Bκ * Bκ * sNum (recPres L)) * Bv * sNum (recPres L)) ≤ E)
    (hEn : Dκ * sDen (recPres L) * sDen (recPres L) ≤ E)
    (hEn' : kmax * kmax * ((recPres L).dimension * (recPres L).dimension * (recPres L).dimension *
      (recPres L).dimension * Bκ * Fintype.card R.Reg * sNum (recPres L) * sNum (recPres L)) ≤ E) :
    ∀ (i : Fam.ι) (s : ℕ) {t : ITree V.pieces} (S : V.VTrack t), t.SmallLeaves → S.Coeffs kmax →
      (∀ q (hq : q < t.word.length), letterOf (G (s + q)) = some t.word[q]) → (Fam.F i).LiveWord t.word →
      V.GoodNode Fam eι Γ₀ G D₀ B₀ Tw E kmax i s t (V.foldOfTrack Fam eι Γ₀ gc i s S) S
  | i, s, _, .leaf U k A, hsm, hc, _, _ =>
    good_leafU Fam eι Γ₀ G hdmax hκ hκ0 hv hv0 hEl hEl' hM hM0 i s hsm k hc.1 A hc.2
  | i, s, _, .node (l := l) (r := r) a b k κ, hsm, hc, hlet, hlive =>
    good_joinU Fam eι Γ₀ gc hlt hstep hM0 G code hcode letterOf hgcd hall hκ0 hEn hEn' i s k hc.2.2.1 κ
      (fun i b₁ b₂ => hκ _ (hc.2.2.2 i b₁ b₂))
      (good_foldOfTrack hlt hstep hM hM0 G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn hEn' i s a
        hsm.1 hc.1 (classLetters_left G letterOf s l r hlet) (VerComp.LiveWord.left hlive))
      (good_foldOfTrack hlt hstep hM hM0 G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn hEn'
        (nextMember Fam i l.word) (s + l.word.length) b hsm.2 hc.2.1 (classLetters_drop G letterOf s l.word r.word hlet)
        (liveWord_right_nextMember Fam hlt hstep i l.word r.word hlive))
      hlet hlive

end Nodes

/-! ## The values of the tree of the fold -/

section Evals

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)
  {C : Type} [Fintype C] [DecidableEq C] (G : ℕ → C) (code : C → ℕ) (letterOf : C → Option (Fin V.pieces))
  {Kf Ko co Kv cv Ke dmax dspin N D₀ B₀ Tw E DΓ BΓ cg Dκ Bκ Dv Bv kmax : ℕ}

local notation "VB" => ValBounds R Kf Ko co 3 Kv cv (Fintype.card R.Reg + dmax) Ke
  (Fintype.card R.Reg * (2 ^ Fintype.card C * Fintype.card R.Reg)) (dspin * Fintype.card C) (V.keyExt M) N

variable (snake : R.Snake) (hlt : Fam.LiveTransports) (hb : R.StandardBends) (hd : ∀ a, V.spin a ≤ dspin)
  (hstep : Fam.Stepwise) (hM : ∀ i, (V.memberOf Fam i).ActMul) (hA : ∀ i, (V.memberOf Fam i).ActAdj)
  (hJ : ∀ (i : Fam.ι) (A : List (Fin V.pieces)) (C : Type) [DecidableEq C] (cls : Fin A.length → C)
    (D : (V.memberOf Fam i).NMor [] A),
    D.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).classAverageOp A cls) →
      ocomp laws (pieceProj laws V.reader (Fam.F i).comp A) (act laws V.pass A D.1) = act laws V.pass A D.1)
  (hM0 : 0 < M) (hcode : Function.Injective code) (hgcd : gc = code ∘ G)
  (hdmax : ∀ a, R.letterDim a ≤ dmax) (hKf : famConst L R D₀ B₀ Tw dmax ≤ Kf)
  (hleaf : ∀ (i : Fam.ι) (U : List (Fin V.pieces)) (x : NodeVal L.K), V.IsLeafU Fam eι (Γ₀ ++ lineUnits R) U x →
    ∀ (cls : Fin U.length → C) (D : (V.memberOf Fam i).NMor [] U),
    D.ω = opCoords (V := (V.memberOf Fam i).toShared) U ((V.memberOf Fam i).classAverageOp U cls) →
      U.length ≤ 1 ∧ FamBounded Kf 1 ((V.memberOf Fam i).labelFamily U D x.2.2) ∧
        ∀ ℓ ∈ x.2.2, ∀ p ∈ ℓ, p.1 ≤ Fintype.card R.Reg + dmax ∧ p.2 ≤ Fintype.card R.Reg + dmax)
  (hall : ∀ t : ITree V.pieces, t.SmallLeaves → ∀ X ∈ V.allKeysOf Fam eι t, KeyBounded D₀ B₀ Tw t.leaves.length X)
  (hKo : 5 * Nat.size (heightBase L R D₀ B₀ Tw dmax) ≤ Ko) (hco : ∀ n, M * V.codeCount n ≤ co * (n + 1) ^ 3)
  (hΓ : ∀ G' ∈ Γ₀ ++ lineUnits R, MatBound (recPres L) DΓ BΓ G')
  (hKv : 7 * Nat.size (E + DΓ + BΓ + sDen (recPres L) + sNum (recPres L) + (recPres L).dimension +
    Fintype.card R.Reg + dmax + 2) ≤ Kv)
  (hcv : (Γ₀ ++ lineUnits R).length * kmax ≤ cv) (hgcb : ∀ k, gc k ≤ cg)
  (hKe : 2 * natBitEncoding.size M + 2 * (2 * natBitEncoding.size V.pieces + natBitEncoding.size cg + 2) + 3 ≤ Ke)
  (hκ : ∀ x ∈ R.coeffVals laws, (recPres L).CoordinateBound Dκ Bκ x) (hκ0 : 0 < Dκ)
  (hv : ∀ (U : List (Fin V.pieces)) q, MatBound (recPres L) Dv Bv (V.posVec U q)) (hv0 : 0 < Dv)
  (hEl : Dκ * Dκ * sDen (recPres L) * Dv * sDen (recPres L) ≤ E)
  (hEl' : R.dimMax dmax * ((recPres L).dimension * (recPres L).dimension * ((recPres L).dimension *
    (recPres L).dimension * Bκ * Bκ * sNum (recPres L)) * Bv * sNum (recPres L)) ≤ E)
  (hEn : Dκ * sDen (recPres L) * sDen (recPres L) ≤ E)
  (hEn' : kmax * kmax * ((recPres L).dimension * (recPres L).dimension * (recPres L).dimension *
    (recPres L).dimension * Bκ * Fintype.card R.Reg * sNum (recPres L) * sNum (recPres L)) ≤ E)

include snake hlt hb hd hstep hM hA hJ hM0 hcode hgcd hdmax hKf hleaf hall hKo hco hΓ hKv hcv hgcb hKe hκ hκ0 hv hv0
  hEl hEl' hEn hEn'

/-- **Every value of the tree of the fold along a track of coefficient values has the bounds of `ValBounds`**
(Section 15), at a level at least its number of leaves. -/
theorem evals_jvOfTrack (hcp : Fam.ClassParity) : ∀ (i : Fam.ι) (s : ℕ) {t : ITree V.pieces} (S : V.VTrack t),
    t.SmallLeaves →
    S.Coeffs kmax → (∀ q (hq : q < t.word.length), letterOf (G (s + q)) = some t.word[q]) →
    (Fam.F i).LiveWord t.word → t.leaves.length ≤ N →
    ∀ x ∈ (V.jvOfTrack Fam eι Γ₀ gc i s S).evals (P := recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M), VB x
  | i, s, _, .leaf U k A, hsm, hc, hlet, hlive, hN, x, hx => by
    obtain rfl := List.mem_singleton.mp hx
    exact valBounds_of_good (hcp := hcp) Fam eι Γ₀ gc snake hlt hb hd hM hA hJ G hdmax hKf hleaf hall hKo hco hΓ hKv
        hcv hgcb hKe
      (good_foldOfTrack Fam eι Γ₀ gc hlt hstep hM hM0 G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn
        hEn' i s (.leaf U k A) hsm hc hlet hlive) hN (cls_of_letters G letterOf s hlet) hlive
  | i, s, _, .node (l := l) (r := r) a b k κ, hsm, hc, hlet, hlive, hN, x, hx => by
    have hll := classLetters_left G letterOf s l r hlet
    have hal : (Fam.F i).LiveWord l.word := VerComp.LiveWord.left hlive
    have hrl := classLetters_drop G letterOf s l.word r.word hlet
    have har := liveWord_right_nextMember Fam hlt hstep i l.word r.word hlive
    have hNlr := hN
    rw [leaves_length_node] at hNlr
    exact (evals_node_step (hcp := hcp) Fam eι Γ₀ gc G code letterOf snake hlt hb hd hstep hM hA hJ hM0 hcode hgcd
        hdmax hKf hleaf
      hall hKo hco hΓ hKv hcv hgcb hKe hκ hκ0 hEn hEn' i (nextMember Fam i l.word) s
      (V.foldOfTrack Fam eι Γ₀ gc i s a)
      (V.foldOfTrack Fam eι Γ₀ gc (nextMember Fam i l.word) (s + l.word.length) b) a b k a.dim b.dim κ rfl rfl
      hc.2.2.1 hc.2.2.2 _ _ (jvOfTrack_eval Fam eι Γ₀ gc R.conj (Fintype.card R.Reg) i s a)
      (jvOfTrack_eval Fam eι Γ₀ gc R.conj (Fintype.card R.Reg) _ _ b)
      (good_foldOfTrack Fam eι Γ₀ gc hlt hstep hM hM0 G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn
        hEn' i s a hsm.1 hc.1 hll hal)
      (good_foldOfTrack Fam eι Γ₀ gc hlt hstep hM hM0 G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn
        hEn' _ _ b hsm.2 hc.2.1 hrl har) hlet hlive hN
      (evals_jvOfTrack (hcp := hcp) i s a hsm.1 hc.1 hll hal (by omega))
      (evals_jvOfTrack (hcp := hcp) _ _ b hsm.2 hc.2.1 hrl har (by omega))).1 x hx

end Evals

/-! ## The cap of the tree of the fold -/

section Cap

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- **The tree of the fold along a track has at least as many nodes as its tree of intervals has leaves.** -/
theorem leaves_le_size_jvOfTrack : ∀ (i : Fam.ι) (s : ℕ) {t : ITree V.pieces} (S : V.VTrack t),
    t.leaves.length ≤ (V.jvOfTrack Fam eι Γ₀ gc i s S).size
  | _, _, _, .leaf _ _ _ => le_rfl
  | i, s, _, .node (l := l) a b _ _ => by
    have h₁ := leaves_le_size_jvOfTrack i s a
    have h₂ := leaves_le_size_jvOfTrack (nextMember Fam i l.word) (s + l.word.length) b
    rw [leaves_length_node]
    show _ ≤ (V.jvOfTrack Fam eι Γ₀ gc i s a).size +
      (V.jvOfTrack Fam eι Γ₀ gc (nextMember Fam i l.word) (s + l.word.length) b).size + 1
    omega

/-- **The cap of the fold along a track of coefficient values** (Section 15): there is `K`, fixed
by the number `kmax` of vectors at the nodes, the class type `C` and the bound `cg` of the class codes, such that
every value of the tree of the fold along a track of coefficient values with at most `kmax` vectors at every node,
whose word of pieces is live at its member, has encoded size at most `K (n + 1)^K`, `n` the number of nodes of the
tree of the fold. -/
theorem exists_cap_jvOfTrack (hcp : Fam.ClassParity) (snake : R.Snake) (hlt : Fam.LiveTransports) (hb :
    R.StandardBends) {dspin : ℕ}
    (hd : ∀ a, V.spin a ≤ dspin) (hstep : Fam.Stepwise) (hM : ∀ i, (V.memberOf Fam i).ActMul)
    (hA : ∀ i, (V.memberOf Fam i).ActAdj)
    (hJ : ∀ (i : Fam.ι) (A : List (Fin V.pieces)) (C : Type) [DecidableEq C] (cls : Fin A.length → C)
      (D : (V.memberOf Fam i).NMor [] A),
      D.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).classAverageOp A cls) →
        ocomp laws (pieceProj laws V.reader (Fam.F i).comp A) (act laws V.pass A D.1) = act laws V.pass A D.1)
    (hM0 : 0 < M) (C : Type) [Fintype C] [DecidableEq C] {dmax cg : ℕ} (kmax : ℕ)
    (hdmax : ∀ a, R.letterDim a ≤ dmax) :
    ∃ K : ℕ, ∀ (gc : ℕ → ℕ) (G : ℕ → C) (code : C → ℕ), Function.Injective code →
      ∀ (letterOf : C → Option (Fin V.pieces)), gc = code ∘ G → (∀ k, gc k ≤ cg) →
      ∀ (i : Fam.ι) {t : ITree V.pieces} (S : V.VTrack t), t.SmallLeaves → S.Coeffs kmax →
      (∀ q (hq : q < t.word.length), letterOf (G q) = some t.word[q]) → (Fam.F i).LiveWord t.word →
      ∀ x ∈ (V.jvOfTrack Fam eι Γ₀ gc i 0 S).evals (P := recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M),
        (valXBits (recPres L) (V.keyExt M)).size x ≤ K * ((V.jvOfTrack Fam eι Γ₀ gc i 0 S).size + 1) ^ K := by
  classical
  obtain ⟨D₀, B₀, hD₀, hleafK⟩ := exists_leafKeys_bound Fam eι
  obtain ⟨Tw, hTw⟩ : ∃ Tw, Tw = Fintype.card R.Reg * V.winBound + V.winBound + 1 := ⟨_, rfl⟩
  have hall : ∀ t : ITree V.pieces, t.SmallLeaves → ∀ X ∈ V.allKeysOf Fam eι t,
      KeyBounded D₀ B₀ Tw t.leaves.length X :=
    fun t ht => allKeysOf_bounded Fam eι hD₀ (by omega) (by omega) (by omega) hleafK t ht
  obtain ⟨Dκ, Bκ, hκ0, hκ⟩ := R.exists_coeffVals_bound laws
  obtain ⟨Dv, Bv, hv0, hv⟩ := exists_posVec_bound (V := V.toShared)
  obtain ⟨Dl, Bl, hDl, hfaml⟩ := exists_leafFam_bound Fam eι
  obtain ⟨DΓ, BΓ, hDΓ, hΓb⟩ := exists_coordinateBound_fintype (P := recPres L)
    fun x : Fin (Γ₀ ++ lineUnits R).length × (R.Reg × Unit) × (R.Reg × Unit) =>
      (Γ₀ ++ lineUnits R).get x.1 x.2.1 x.2.2
  have hΓ : ∀ G' ∈ Γ₀ ++ lineUnits R, MatBound (recPres L) DΓ BΓ G' := by
    intro G' hG'
    obtain ⟨j, rfl⟩ := List.get_of_mem hG'
    exact ⟨hDΓ, fun p q => hΓb (j, p, q)⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Dκ * Dκ * sDen (recPres L) * Dv * sDen (recPres L) +
      R.dimMax dmax * ((recPres L).dimension * (recPres L).dimension * ((recPres L).dimension *
        (recPres L).dimension * Bκ * Bκ * sNum (recPres L)) * Bv * sNum (recPres L)) +
      Dκ * sDen (recPres L) * sDen (recPres L) +
      kmax * kmax * ((recPres L).dimension * (recPres L).dimension * (recPres L).dimension *
        (recPres L).dimension * Bκ * Fintype.card R.Reg * sNum (recPres L) * sNum (recPres L)) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := treeFoldX_cap_level hdmax (famConst L R D₀ B₀ Tw dmax + (Dl + Bl))
    (5 * Nat.size (heightBase L R D₀ B₀ Tw dmax))
    (M * (1 + Fintype.card R.Reg * Fintype.card R.Reg + (2 * V.pieces + 8 * V.pieces * V.winBound +
      32 * (1 + Fintype.card R.Reg * Fintype.card R.Reg) * V.pieces * V.winBound * V.winBound))) 3
    (7 * Nat.size (E + DΓ + BΓ + sDen (recPres L) + sNum (recPres L) + (recPres L).dimension +
      Fintype.card R.Reg + dmax + 2)) ((Γ₀ ++ lineUnits R).length * kmax)
    (Fintype.card R.Reg + dmax)
    (2 * natBitEncoding.size M + 2 * (2 * natBitEncoding.size V.pieces + natBitEncoding.size cg + 2) + 3)
    (Fintype.card R.Reg * (2 ^ Fintype.card C * Fintype.card R.Reg)) (dspin * Fintype.card C) R.conj
    (Fintype.card R.Reg) (V.keyExt M)
  refine ⟨K, fun gc G code hcode letterOf hgcd hgcb i t S hsm hc hlet hlive x hx =>
    hK _ _ (fun y hy => ?_) x hx⟩
  exact evals_jvOfTrack (hcp := hcp) Fam eι Γ₀ gc G code letterOf snake hlt hb hd hstep hM hA hJ hM0 hcode hgcd hdmax
    (Nat.le_add_right _ _)
    (fun i U x hx cls D hD => leafU_bound Fam eι hdmax hDl (Nat.le_add_left _ _) hfaml (Γ₀ ++ lineUnits R) i U x hx
      cls D hD) hall le_rfl
    (fun n => (Nat.mul_le_mul_left M (codeCount_le n)).trans (le_of_eq (by ring)))
    hΓ le_rfl le_rfl hgcb le_rfl hκ hκ0 hv hv0 (by omega) (by omega) (by omega) (by omega) i 0 S hsm hc
    (fun q hq => by rw [Nat.zero_add]; exact hlet q hq) hlive (leaves_le_size_jvOfTrack Fam eι Γ₀ gc i 0 S) y hy

/-- **The capped fold of the tree of the fold along a track of coefficient values returns the value of its root**
(Section 15): there is `K`, fixed by `kmax`, the class type and the bound of the class codes,
such that every cap `Cf (s + 1)^ef` of the size `s` of the input with `2K + 2 ≤ Cf` and `K + 1 ≤ ef` holds the fold
along every track of coefficient values with at most `kmax` vectors at every node whose word of pieces is live at its
member. -/
theorem exists_boundedFold_jvOfTrack (hcp : Fam.ClassParity) (snake : R.Snake) (hlt : Fam.LiveTransports) (hb :
    R.StandardBends) {dspin : ℕ}
    (hd : ∀ a, V.spin a ≤ dspin) (hstep : Fam.Stepwise) (hM : ∀ i, (V.memberOf Fam i).ActMul)
    (hA : ∀ i, (V.memberOf Fam i).ActAdj)
    (hJ : ∀ (i : Fam.ι) (A : List (Fin V.pieces)) (C : Type) [DecidableEq C] (cls : Fin A.length → C)
      (D : (V.memberOf Fam i).NMor [] A),
      D.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).classAverageOp A cls) →
        ocomp laws (pieceProj laws V.reader (Fam.F i).comp A) (act laws V.pass A D.1) = act laws V.pass A D.1)
    (hM0 : 0 < M) (C : Type) [Fintype C] [DecidableEq C] {dmax cg : ℕ} (kmax : ℕ)
    (hdmax : ∀ a, R.letterDim a ≤ dmax) :
    ∃ K : ℕ, ∀ Cf ef : ℕ, 2 * K + 2 ≤ Cf → K + 1 ≤ ef →
      ∀ (gc : ℕ → ℕ) (G : ℕ → C) (code : C → ℕ), Function.Injective code →
      ∀ (letterOf : C → Option (Fin V.pieces)), gc = code ∘ G → (∀ k, gc k ≤ cg) →
      ∀ (i : Fam.ι) {t : ITree V.pieces} (S : V.VTrack t), t.SmallLeaves → S.Coeffs kmax →
      (∀ q (hq : q < t.word.length), letterOf (G q) = some t.word[q]) → (Fam.F i).LiveWord t.word →
      (EvenProg.boundedFold (stackXBits (recPres L) (V.keyExt M)) (entryXBits (recPres L) (V.keyExt M))
          (joinStepXr (recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M)) [] Cf ef).run
        ([], ((V.jvOfTrack Fam eι Γ₀ gc i 0 S).preEntries (valX₀ (V.keyExt M))).reverse) =
        [(V.jvOfTrack Fam eι Γ₀ gc i 0 S).eval (P := recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M)] := by
  obtain ⟨K, hK⟩ := exists_cap_jvOfTrack (hcp := hcp) Fam eι Γ₀ snake hlt hb hd hstep hM hA hJ hM0 C (cg := cg) kmax
      hdmax
  refine ⟨K, fun Cf ef hCf hef gc G code hcode letterOf hgcd hgcb i t S hsm hc hlet hlive => ?_⟩
  rw [EvenProg.boundedFold_run]
  · have h := stateAfterXr_pre (P := recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M)
      (V.jvOfTrack Fam eι Γ₀ gc i 0 S) []
    simp only [stateAfter] at h
    exact h
  · intro consumed rest h
    have hB := hK gc G code hcode letterOf hgcd hgcb i S hsm hc hlet hlive
    have hst := stateAfterXr_size_le (P := recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M)
      (V.jvOfTrack Fam eι Γ₀ gc i 0 S) _ hB consumed ⟨rest, h.symm⟩
    have hS : (V.jvOfTrack Fam eι Γ₀ gc i 0 S).size ≤
        (prodBitEncoding (stackXBits (recPres L) (V.keyExt M))
          (listBitEncoding (entryXBits (recPres L) (V.keyExt M)))).size
            ([], ((V.jvOfTrack Fam eι Γ₀ gc i 0 S).preEntries (valX₀ (V.keyExt M))).reverse) := by
      have h2 := length_le_listBitEncodingSize (entryXBits (recPres L) (V.keyExt M))
        ((V.jvOfTrack Fam eι Γ₀ gc i 0 S).preEntries (valX₀ (V.keyExt M))).reverse
      have h3 : ((V.jvOfTrack Fam eι Γ₀ gc i 0 S).preEntries (valX₀ (V.keyExt M))).reverse.length =
          (V.jvOfTrack Fam eι Γ₀ gc i 0 S).size := by
        rw [List.length_reverse]
        exact JVTreeX.length_preEntries _ _
      rw [prodBitEncoding_size]
      dsimp only
      omega
    exact hst.trans ((foldCap_le K _ _ hS).trans (Nat.mul_le_mul hCf (Nat.pow_le_pow_right (Nat.succ_pos _) hef)))

end Cap

end VerificationData

end SymPlGH.Evaluation.Odd.Record
