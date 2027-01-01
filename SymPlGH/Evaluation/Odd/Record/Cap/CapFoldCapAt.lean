module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapFoldTrackAt
public import SymPlGH.Evaluation.Odd.Record.JoinTreeFoldAt
public import SymPlGH.Evaluation.Odd.Record.Cap.CapFoldCap

/-!
# The cap of the fold along a track of coefficient values at the members of a family

See Section 15.

A track whose leaves have coefficients that are products of two coefficient values, whose joins have coefficient
values, and whose nodes carry at most `kmax` vectors (`VerShared.VTrack.Coeffs`) gives a tree with keys at the
members of a family whose nodes have the facts of `PhaseWire.GoodNode` when the transport along its word is defined
(`PhaseWire.good_foldOfTrack`). Every value of the tree of the fold along such a track whose word is read at its
member then has the bounds of `ValBounds` at its number of leaves (`PhaseWire.evals_jvOfTrack`), so the fold has the
cap `K (n + 1)^K`, `K` fixed by `kmax`, the class type and the bound of the class codes
(`PhaseWire.exists_cap_jvOfTrack`), and the capped fold over its reversed entries returns its root
(`PhaseWire.exists_boundedFold_jvOfTrack`).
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

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseWire

open VerShared (VTrack classLetters_left classLetters_drop cls_of_letters leaves_length_node exists_posVec_bound)
open VerShared (opCoords classAverageOp)

variable {V : VerShared R laws} {A : PhaseAction V}

/-! ## The facts of the nodes -/

section Nodes

variable {Wa : PhaseWire A} {F : PhaseFamily A} {Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)} {gc : ℕ → ℕ}

/-- **The tree with keys along a track of coefficient values has the facts of `GoodNode`** at every node, when the
transport along its word from its member is defined. -/
theorem good_foldOfTrack (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hAL : ∀ i, (F.F i).ActionLaws) (hlive : F.LivePropagates) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (G : ℕ → Cl) (code : Cl → ℕ) (hcode : Function.Injective code) (letterOf : Cl → Option (Fin V.pieces))
    (hgcd : gc = code ∘ G) {D₀ B₀ Tw E kmax Dκ Bκ Dv Bv dmax : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax)
    (hall : ∀ (t : ITree V.pieces) (i : F.ι), t.SmallLeaves → (F.trm i t.word).isSome →
      ∀ X ∈ Wa.keysAt F i t, KeyBounded D₀ B₀ Tw t.leaves.length X)
    (hκ : ∀ x ∈ R.coeffVals laws, (recPres L).CoordinateBound Dκ Bκ x) (hκ0 : 0 < Dκ)
    (hv : ∀ (U : List (Fin V.pieces)) q, MatBound (recPres L) Dv Bv (V.posVec U q)) (hv0 : 0 < Dv)
    (hEl : Dκ * Dκ * sDen (recPres L) * Dv * sDen (recPres L) ≤ E)
    (hEl' : R.dimMax dmax * ((recPres L).dimension * (recPres L).dimension * ((recPres L).dimension *
      (recPres L).dimension * Bκ * Bκ * sNum (recPres L)) * Bv * sNum (recPres L)) ≤ E)
    (hEn : Dκ * sDen (recPres L) * sDen (recPres L) ≤ E)
    (hEn' : kmax * kmax * ((recPres L).dimension * (recPres L).dimension * (recPres L).dimension *
      (recPres L).dimension * Bκ * Fintype.card R.Reg * sNum (recPres L) * sNum (recPres L)) ≤ E) :
    ∀ (i : F.ι) (s : ℕ) {t : ITree V.pieces} (S : VTrack (V := V) t), t.SmallLeaves → S.Coeffs kmax →
      (∀ q (hq : q < t.word.length), letterOf (G (s + q)) = some t.word[q]) → (F.trm i t.word).isSome →
      Wa.GoodNode F Γ₀ G D₀ B₀ Tw E kmax i s t (Wa.foldOfTrack F Γ₀ gc i s S) S
  | i, s, _, .leaf U k cf, hsm, hc, _, _ =>
    good_leafU hA hAL G hdmax hκ hκ0 hv hv0 hEl hEl' i s hsm k hc.1 cf hc.2
  | i, s, _, .node (l := l) (r := r) a b k κ, hsm, hc, hlet, hsome => by
    have hsome' : (F.trm i (l.word ++ r.word)).isSome := hsome
    have hsl : (F.trm i l.word).isSome := by
      rw [PhaseFamily.trm_left_of_isSome hF i l.word r.word hsome']
      rfl
    exact good_joinU hA hF hW hC hlive G code hcode letterOf hgcd hall hκ0 hEn hEn' i s k hc.2.2.1 κ
      (fun i b₁ b₂ => hκ _ (hc.2.2.2 i b₁ b₂))
      (good_foldOfTrack hA hF hW hC hAL hlive G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn hEn'
        i s a hsm.1 hc.1 (classLetters_left G letterOf s l r hlet) hsl)
      (good_foldOfTrack hA hF hW hC hAL hlive G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn hEn'
        (F.nextMember i l.word) (s + l.word.length) b hsm.2 hc.2.1 (classLetters_drop G letterOf s l.word r.word hlet)
        (PhaseFamily.trm_right_of_isSome hF i l.word r.word hsome'))
      hlet hsome

end Nodes

/-! ## The values of the tree of the fold -/

section Evals

variable {Wa : PhaseWire A} {F : PhaseFamily A} {M : ℕ} {eι : F.ι ≃ Fin M}
  {Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)} {gc : ℕ → ℕ}
  {Cl : Type} [Fintype Cl] [DecidableEq Cl] (G : ℕ → Cl) (code : Cl → ℕ) (letterOf : Cl → Option (Fin V.pieces))
  {Kf Ko co Kv cv Ke dmax dspin N D₀ B₀ Tw E DΓ BΓ cg Dκ Bκ Dv Bv kmax : ℕ}

local notation "VB" => ValBounds R Kf Ko co 3 Kv cv (Fintype.card R.Reg + dmax) Ke
  (Fintype.card R.Reg * (2 ^ Fintype.card Cl * Fintype.card R.Reg)) (dspin * Fintype.card Cl) A.keyExtAt N

variable (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) (hAL : ∀ i, (F.F i).ActionLaws)
  (hlive : F.LivePropagates) (hd : ∀ a, V.spin a ≤ dspin) (hcode : Function.Injective code) (hgcd : gc = code ∘ G)
  (hdmax : ∀ a, R.letterDim a ≤ dmax) (hKf : famConst L R D₀ B₀ Tw dmax ≤ Kf)
  (hleaf : ∀ (i : F.ι) (U : List (Fin V.pieces)) (x : NodeVal L.K), Wa.IsLeafAt F (Γ₀ ++ lineUnits R) U x →
    (F.F i).LiveWord U → ∀ (cls : Fin U.length → Cl) (D : (F.F i).NMor [] U),
    D.ω = opCoords U (V.classAverageOp U cls) →
      U.length ≤ 1 ∧ FamBounded Kf 1 (PhaseComp.labelFamily U D x.2.2) ∧
        ∀ ℓ ∈ x.2.2, ∀ p ∈ ℓ, p.1 ≤ Fintype.card R.Reg + dmax ∧ p.2 ≤ Fintype.card R.Reg + dmax)
  (hall : ∀ (t : ITree V.pieces) (i : F.ι), t.SmallLeaves → (F.trm i t.word).isSome →
    ∀ X ∈ Wa.keysAt F i t, KeyBounded D₀ B₀ Tw t.leaves.length X)
  (hKo : 5 * Nat.size (heightBase L R D₀ B₀ Tw dmax) ≤ Ko) (hco : ∀ n, A.codeCount n ≤ co * (n + 1) ^ 3)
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

include hA hF hW hC hAL hlive hd hcode hgcd hdmax hKf hleaf hall hKo hco hΓ hKv hcv hgcb hKe hκ hκ0 hv hv0 hEl hEl'
  hEn hEn'

/-- **Every value of the tree of the fold along a track of coefficient values has the bounds of `ValBounds`**
(Section 15), at a level at least its number of leaves, when the transport along its word from its member is
defined and its word is read at its member. -/
theorem evals_jvOfTrack : ∀ (i : F.ι) (s : ℕ) {t : ITree V.pieces} (S : VTrack (V := V) t), t.SmallLeaves →
    S.Coeffs kmax → (∀ q (hq : q < t.word.length), letterOf (G (s + q)) = some t.word[q]) →
    (F.trm i t.word).isSome → (F.F i).LiveWord t.word → t.leaves.length ≤ N →
    ∀ x ∈ (Wa.jvOfTrack F eι Γ₀ gc i s S).evals (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt, VB x
  | i, s, _, .leaf U k cf, hsm, hc, hlet, hsome, hlw, hN, x, hx => by
    obtain rfl := List.mem_singleton.mp hx
    exact valBounds_of_good (eι := eι) hA hF hAL hlive hd G hdmax hKf hleaf hall hKo hco hΓ hKv hcv hgcb hKe
      (good_foldOfTrack hA hF hW hC hAL hlive G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn hEn'
        i s (.leaf U k cf) hsm hc hlet hsome) hN (cls_of_letters G letterOf s hlet) hsome hlw
  | i, s, _, .node (l := l) (r := r) a b k κ, hsm, hc, hlet, hsome, hlw, hN, x, hx => by
    have hsome' : (F.trm i (l.word ++ r.word)).isSome := hsome
    have hlw' : (F.F i).LiveWord (l.word ++ r.word) := hlw
    have hsl : (F.trm i l.word).isSome := by
      rw [PhaseFamily.trm_left_of_isSome hF i l.word r.word hsome']
      rfl
    have hsr := PhaseFamily.trm_right_of_isSome hF i l.word r.word hsome'
    have hll := classLetters_left G letterOf s l r hlet
    have hal : (F.F i).LiveWord l.word := PhaseComp.LiveWord.left hlw'
    have hrl := classLetters_drop G letterOf s l.word r.word hlet
    have har := PhaseFamily.liveWord_right_nextMember hF hlive i l.word r.word hsome' hlw'
    have hNlr := hN
    rw [leaves_length_node] at hNlr
    exact (evals_node_step G code letterOf hA hF hW hC hAL hlive hd hcode hgcd hdmax hKf hleaf hall hKo hco hΓ hKv
      hcv hgcb hKe hκ hκ0 hEn hEn' i (F.nextMember i l.word) s
      (Wa.foldOfTrack F Γ₀ gc i s a)
      (Wa.foldOfTrack F Γ₀ gc (F.nextMember i l.word) (s + l.word.length) b) a b k a.dim b.dim κ rfl rfl
      hc.2.2.1 hc.2.2.2 _ _ (jvOfTrack_eval Wa F eι Γ₀ gc R.conj (Fintype.card R.Reg) i s a)
      (jvOfTrack_eval Wa F eι Γ₀ gc R.conj (Fintype.card R.Reg) _ _ b)
      (good_foldOfTrack hA hF hW hC hAL hlive G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn hEn'
        i s a hsm.1 hc.1 hll hsl)
      (good_foldOfTrack hA hF hW hC hAL hlive G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn hEn'
        _ _ b hsm.2 hc.2.1 hrl hsr) hlet hsome hlw hN
      (evals_jvOfTrack i s a hsm.1 hc.1 hll hsl hal (by omega))
      (evals_jvOfTrack _ _ b hsm.2 hc.2.1 hrl hsr har (by omega))).1 x hx

end Evals

/-! ## The cap of the tree of the fold -/

section Cap

variable (Wa : PhaseWire A) (F : PhaseFamily A) {M : ℕ} (eι : F.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- **The tree of the fold along a track has at least as many nodes as its tree of intervals has leaves.** -/
theorem leaves_le_size_jvOfTrack : ∀ (i : F.ι) (s : ℕ) {t : ITree V.pieces} (S : VTrack (V := V) t),
    t.leaves.length ≤ (Wa.jvOfTrack F eι Γ₀ gc i s S).size
  | _, _, _, .leaf _ _ _ => le_rfl
  | i, s, _, .node (l := l) a b _ _ => by
    have h₁ := leaves_le_size_jvOfTrack i s a
    have h₂ := leaves_le_size_jvOfTrack (F.nextMember i l.word) (s + l.word.length) b
    rw [leaves_length_node]
    show _ ≤ (Wa.jvOfTrack F eι Γ₀ gc i s a).size +
      (Wa.jvOfTrack F eι Γ₀ gc (F.nextMember i l.word) (s + l.word.length) b).size + 1
    omega

/-- **The cap of the fold along a track of coefficient values** (Section 15): there is `K`, fixed
by the number `kmax` of vectors at the nodes, the class type `Cl` and the bound `cg` of the class codes, such that
every value of the tree of the fold along a track of coefficient values with at most `kmax` vectors at every node,
whose word of pieces is read at its member and along which the transport from its member is defined, has encoded
size at most `K (n + 1)^K`, `n` the number of nodes of the tree of the fold. -/
theorem exists_cap_jvOfTrack (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hAL : ∀ i, (F.F i).ActionLaws) (hlive : F.LivePropagates) {dspin : ℕ} (hd : ∀ a, V.spin a ≤ dspin)
    (Cl : Type) [Fintype Cl] [DecidableEq Cl] {dmax cg : ℕ} (kmax : ℕ) (hdmax : ∀ a, R.letterDim a ≤ dmax) :
    ∃ K : ℕ, ∀ (gc : ℕ → ℕ) (G : ℕ → Cl) (code : Cl → ℕ), Function.Injective code →
      ∀ (letterOf : Cl → Option (Fin V.pieces)), gc = code ∘ G → (∀ k, gc k ≤ cg) →
      ∀ (i : F.ι) {t : ITree V.pieces} (S : VTrack (V := V) t), t.SmallLeaves → S.Coeffs kmax →
      (∀ q (hq : q < t.word.length), letterOf (G q) = some t.word[q]) → (F.trm i t.word).isSome →
      (F.F i).LiveWord t.word →
      ∀ x ∈ (Wa.jvOfTrack F eι Γ₀ gc i 0 S).evals (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt,
        (valXBits (recPres L) A.keyExtAt).size x ≤ K * ((Wa.jvOfTrack F eι Γ₀ gc i 0 S).size + 1) ^ K := by
  classical
  obtain ⟨D₀, B₀, hD₀, hleafK⟩ := exists_leafKeysAt_bound Wa F eι
  obtain ⟨Tw, hTw⟩ : ∃ Tw, Tw = Fintype.card R.Reg * A.winBound + A.winBound + 1 := ⟨_, rfl⟩
  have hall : ∀ (t : ITree V.pieces) (i : F.ι), t.SmallLeaves → (F.trm i t.word).isSome →
      ∀ X ∈ Wa.keysAt F i t, KeyBounded D₀ B₀ Tw t.leaves.length X :=
    fun t i ht hs => keysAt_bounded_of_leaf hA hF hW hC hD₀ (by omega) (by omega) (by omega) hleafK t i ht hs
  obtain ⟨Dκ, Bκ, hκ0, hκ⟩ := R.exists_coeffVals_bound laws
  obtain ⟨Dv, Bv, hv0, hv⟩ := exists_posVec_bound (V := V)
  obtain ⟨Dl, Bl, hDl, hfaml⟩ := exists_leafFamAt_bound F eι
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
    (1 + Fintype.card R.Reg * Fintype.card R.Reg + (2 * V.pieces + 8 * V.pieces * A.winBound +
      32 * (1 + Fintype.card R.Reg * Fintype.card R.Reg) * V.pieces * A.winBound * A.winBound)) 3
    (7 * Nat.size (E + DΓ + BΓ + sDen (recPres L) + sNum (recPres L) + (recPres L).dimension +
      Fintype.card R.Reg + dmax + 2)) ((Γ₀ ++ lineUnits R).length * kmax)
    (Fintype.card R.Reg + dmax)
    (2 * natBitEncoding.size M + 2 * (2 * natBitEncoding.size V.pieces + natBitEncoding.size cg + 2) + 3)
    (Fintype.card R.Reg * (2 ^ Fintype.card Cl * Fintype.card R.Reg)) (dspin * Fintype.card Cl) R.conj
    (Fintype.card R.Reg) A.keyExtAt
  refine ⟨K, fun gc G code hcode letterOf hgcd hgcb i t S hsm hc hlet hsome hlw x hx =>
    hK _ _ (fun y hy => ?_) x hx⟩
  exact evals_jvOfTrack G code letterOf hA hF hW hC hAL hlive hd hcode hgcd hdmax (Nat.le_add_right _ _)
    (fun i U x hx hl cls D hD => leafAt_bound hdmax hDl (Nat.le_add_left _ _) hfaml (Γ₀ ++ lineUnits R) i U x hx hl
      cls D hD) hall le_rfl A.codeCount_le hΓ le_rfl le_rfl hgcb le_rfl hκ hκ0 hv hv0 (by omega) (by omega)
    (by omega) (by omega) i 0 S hsm hc (fun q hq => by rw [Nat.zero_add]; exact hlet q hq) hsome hlw
    (leaves_le_size_jvOfTrack Wa F eι Γ₀ gc i 0 S) y hy

/-- **The capped fold of the tree of the fold along a track of coefficient values returns the value of its root**
(Section 15): there is `K`, fixed by `kmax`, the class type and the bound of the class codes,
such that every cap `Cf (s + 1)^ef` of the size `s` of the input with `2K + 2 ≤ Cf` and `K + 1 ≤ ef` holds the fold
along every track of coefficient values with at most `kmax` vectors at every node whose word of pieces is read at its
member and along which the transport from its member is defined. -/
theorem exists_boundedFold_jvOfTrack (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hAL : ∀ i, (F.F i).ActionLaws) (hlive : F.LivePropagates) {dspin : ℕ} (hd : ∀ a, V.spin a ≤ dspin)
    (Cl : Type) [Fintype Cl] [DecidableEq Cl] {dmax cg : ℕ} (kmax : ℕ) (hdmax : ∀ a, R.letterDim a ≤ dmax) :
    ∃ K : ℕ, ∀ Cf ef : ℕ, 2 * K + 2 ≤ Cf → K + 1 ≤ ef →
      ∀ (gc : ℕ → ℕ) (G : ℕ → Cl) (code : Cl → ℕ), Function.Injective code →
      ∀ (letterOf : Cl → Option (Fin V.pieces)), gc = code ∘ G → (∀ k, gc k ≤ cg) →
      ∀ (i : F.ι) {t : ITree V.pieces} (S : VTrack (V := V) t), t.SmallLeaves → S.Coeffs kmax →
      (∀ q (hq : q < t.word.length), letterOf (G q) = some t.word[q]) → (F.trm i t.word).isSome →
      (F.F i).LiveWord t.word →
      (EvenProg.boundedFold (stackXBits (recPres L) A.keyExtAt) (entryXBits (recPres L) A.keyExtAt)
          (joinStepXr (recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt) [] Cf ef).run
        ([], ((Wa.jvOfTrack F eι Γ₀ gc i 0 S).preEntries (valX₀ A.keyExtAt)).reverse) =
        [(Wa.jvOfTrack F eι Γ₀ gc i 0 S).eval (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt] := by
  obtain ⟨K, hK⟩ := exists_cap_jvOfTrack Wa F eι Γ₀ hA hF hW hC hAL hlive hd Cl (cg := cg) kmax hdmax
  refine ⟨K, fun Cf ef hCf hef gc G code hcode letterOf hgcd hgcb i t S hsm hc hlet hsome hlw => ?_⟩
  rw [EvenProg.boundedFold_run]
  · have h := stateAfterXr_pre (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt
      (Wa.jvOfTrack F eι Γ₀ gc i 0 S) []
    simp only [stateAfter] at h
    exact h
  · intro consumed rest h
    have hB := hK gc G code hcode letterOf hgcd hgcb i S hsm hc hlet hsome hlw
    have hst := stateAfterXr_size_le (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt
      (Wa.jvOfTrack F eι Γ₀ gc i 0 S) _ hB consumed ⟨rest, h.symm⟩
    have hS : (Wa.jvOfTrack F eι Γ₀ gc i 0 S).size ≤
        (prodBitEncoding (stackXBits (recPres L) A.keyExtAt)
          (listBitEncoding (entryXBits (recPres L) A.keyExtAt))).size
            ([], ((Wa.jvOfTrack F eι Γ₀ gc i 0 S).preEntries (valX₀ A.keyExtAt)).reverse) := by
      have h2 := length_le_listBitEncodingSize (entryXBits (recPres L) A.keyExtAt)
        ((Wa.jvOfTrack F eι Γ₀ gc i 0 S).preEntries (valX₀ A.keyExtAt)).reverse
      have h3 : ((Wa.jvOfTrack F eι Γ₀ gc i 0 S).preEntries (valX₀ A.keyExtAt)).reverse.length =
          (Wa.jvOfTrack F eι Γ₀ gc i 0 S).size := by
        rw [List.length_reverse]
        exact JVTreeX.length_preEntries _ _
      rw [prodBitEncoding_size]
      dsimp only
      omega
    exact hst.trans ((foldCap_le K _ _ hS).trans (Nat.mul_le_mul hCf (Nat.pow_le_pow_right (Nat.succ_pos _) hef)))

end Cap

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
