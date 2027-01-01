module

public import SymPlGH.Paper.Section14RecordPlusEntrySiteRefinement
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeRoot

/-!
# The private expression vanishes off the values of its added readers (Lemma 14.37)

When every private position is kept (`src` has no added position), a match of the closed public and private
expressions makes the private partial sum at a private tuple the public partial sum at the public tuple it reads
(`liftSum_eq_of_matchAt_allKept`). For a second public expression whose sites refine those of the comparison (more
public readers, every added private position now kept), the private expression therefore vanishes at every private
tuple agreeing with a public tuple at the kept positions and differing from given values `pv` at an added position,
as soon as the second public expression vanishes wherever the labels of its new readers differ from `pv`
(`liftSum_eq_zero_of_ref`). This is the hypothesis `hUsome` of the conversion.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)
open scoped BigOperators

section Match

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}
  {X Xe : CompressedExpansion S} {ws ws' : WordProgram}

theorem keptPos_allKept : ∀ (src : List (Option ℕ)) (ps' : List ℕ), src.length = ps'.length →
    (∀ o ∈ src, o ≠ none) → keptPos src ps' = ps'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | o :: src, p :: ps', h, hn => by
      cases o with
      | none => exact absurd rfl (hn none (by simp))
      | some i =>
          have ih := keptPos_allKept src ps' (by simpa using h) (fun o ho => hn o (by simp [ho]))
          simp only [keptPos, List.zip_cons_cons, List.filterMap_cons, Option.map_some] at ih ⊢
          rw [ih]

/-- **With every private position kept, the private partial sum is the public partial sum** at the public tuple it
reads. -/
theorem liftSum_eq_of_matchAt_allKept {c c' : CExpr S} {src : List (Option ℕ)} {forced : List (Option (Fin d))}
    (hm : MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' c c' src forced) {u v : List (Fin n)}
    {E : OExpr S u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (⟨u, v, E⟩, ps)) {E' : OExpr S u v}
    {ps' : List ℕ} (hE' : CExpr.expandVars Xe ws' c' = some (⟨u, v, E'⟩, ps')) (hall : ∀ o ∈ src, o ≠ none)
    (y : List (Fin d)) (hy : y.length = ps.length) (hf : ForcedOK forced y) (ρ : H) :
    liftSum A dim σ P mat Pi readers Θ code hr ρ E ps y =
      liftSum A dim σ P mat Pi readers Θ code hr ρ E' ps' (keptVals src y) := by
  obtain ⟨E₂, ps₂, hE₂, hls, -, -, Hm⟩ := hm E ps hE
  rw [hE'] at hE₂
  simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hE₂
  obtain ⟨rfl, rfl⟩ := hE₂
  rw [(Hm y hy).2 hf ρ, keptPos_allKept src ps' hls hall]

end Match

section Ref

variable {Q : PlusData}

theorem allKept_of_ref {s sp : List (Option ℕ) × List (Option (Fin Q.labels))} {emb : ℕ → ℕ} (h : SiteRef s sp emb) :
    ∀ o ∈ sp.1, o ≠ none := by
  intro o ho
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
  have hj' : j < s.1.length := by rw [← h.len]; exact hj
  cases hs : s.1[j] with
  | none =>
      obtain ⟨p, hp, -⟩ := h.added j (by rw [List.getElem?_eq_getElem hj', hs])
      rw [List.getElem?_eq_getElem hj] at hp
      simp only [Option.some.injEq] at hp
      rw [hp]; simp
  | some i =>
      have hk := h.kept j i (by rw [List.getElem?_eq_getElem hj', hs])
      rw [List.getElem?_eq_getElem hj] at hk
      simp only [Option.some.injEq] at hk
      rw [hk]; simp

theorem filterMap_eq_ofFn {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (g : Fin l.length → β), (∀ j : Fin l.length, f l[j.val] = some (g j)) →
      l.filterMap f = List.ofFn g
  | [], _, _ => rfl
  | a :: l, g, h => by
      have h0 := h ⟨0, by simp⟩
      simp only [List.getElem_cons_zero] at h0
      rw [List.filterMap_cons, h0, List.ofFn_succ]
      simp only
      rw [filterMap_eq_ofFn f l (fun j => g j.succ) fun j => by simpa using h j.succ]
      rfl

theorem keptVals_ofFn_eq {M Np : ℕ} (src : List (Option ℕ)) (hl : src.length = M) (hall : ∀ o ∈ src, o ≠ none)
    (y : Fin Np → Fin Q.labels) (t : Fin M → Fin Q.labels)
    (hyt : ∀ (j : Fin M) (p : Fin Np), srcFin src j = some p → y p = t j)
    (hb : ∀ o ∈ src, ∀ p ∈ o, p < Np) :
    keptVals src (List.ofFn y) = List.ofFn t := by
  subst hl
  unfold keptVals
  refine filterMap_eq_ofFn _ src t fun j => ?_
  cases hs : src[j.val] with
  | none => exact absurd hs (hall _ (List.getElem_mem j.isLt))
  | some p =>
      have hp : p < Np := hb _ (List.getElem_mem j.isLt) p (by rw [hs]; rfl)
      have := hyt j ⟨p, hp⟩ (by simp [srcFin, List.getElem?_eq_getElem j.isLt, hs, hp])
      simp [List.getElem?_ofFn, hp, this]

theorem src_lt_of_ref {s sp : List (Option ℕ) × List (Option (Fin Q.labels))} {emb : ℕ → ℕ} (h : SiteRef s sp emb) :
    ∀ o ∈ sp.1, ∀ p ∈ o, p < sp.2.length := by
  intro o ho p hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
  have hj' : j < s.1.length := by rw [← h.len]; exact hj
  cases hs : s.1[j] with
  | none =>
      obtain ⟨q, hq, hql, -⟩ := h.added j (by rw [List.getElem?_eq_getElem hj', hs])
      rw [List.getElem?_eq_getElem hj] at hq
      simp only [Option.some.injEq] at hq
      rw [hq] at hp; cases hp; exact hql
  | some i =>
      have hk := h.kept j i (by rw [List.getElem?_eq_getElem hj', hs])
      rw [List.getElem?_eq_getElem hj] at hk
      simp only [Option.some.injEq] at hk
      rw [hk] at hp; cases hp
      exact h.embLt i (h.bound j i (by rw [List.getElem?_eq_getElem hj', hs]))

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H]

/-- **The private expression vanishes off the values of its added readers** (the hypothesis `hUsome` of the
conversion): given a second public expression whose sites `sp` refine the sites `s` of the comparison along `emb`,
matching the private expression, and vanishing wherever the label of one of its new readers differs from the value
`pv` of the public tuple read along `emb`, the private expression vanishes at every private tuple agreeing with a
public tuple at the kept positions and differing from `pv` at an added position. -/
theorem liftSum_eq_zero_of_ref (A : RegAlgebra Λ Q.L.K) (dim : Fin Q.R.letters → ℕ) (σ : Fin Q.R.letters → H)
    (P : H → ∀ a, RefPassage Λ (Fin (dim a)) Q.L.K)
    (mat : ∀ k, Matrix (WordIdx dim (Q.R.signature.output k)) (WordIdx dim (Q.R.signature.input k)) Q.L.K)
    (Pi : H → Q.lists → Matrix (Λ × Λ) (Λ × Λ) Q.L.K)
    (Θ : H → ∀ a, Fin (Q.readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) Q.L.K) (ρ₀ : H)
    (Xe : CompressedExpansion Q.R.signature) {wsPub wsPlus wsPriv : WordProgram}
    {cPub cPlus cPriv : CExpr Q.R.signature}
    {s sp : List (Option ℕ) × List (Option (Fin Q.labels))} {emb : ℕ → ℕ} (href : SiteRef s sp emb)
    (hm : MatchAt A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le Q.X Xe wsPub wsPriv cPub cPriv s.1 s.2)
    (hmp : MatchAt A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le Q.X Xe wsPlus wsPriv cPlus cPriv sp.1 sp.2)
    {E : OExpr Q.R.signature [] []} {ps : List ℕ} (hE : CExpr.expandVars Q.X wsPub cPub = some (⟨[], [], E⟩, ps))
    {Ep : OExpr Q.R.signature [] []} {psp : List ℕ}
    (hEp : CExpr.expandVars Q.X wsPlus cPlus = some (⟨[], [], Ep⟩, psp))
    {E' : OExpr Q.R.signature [] []} {ps' : List ℕ} (hE' : CExpr.expandVars Xe wsPriv cPriv = some (⟨[], [], E'⟩, ps'))
    (pv : (Fin ps.length → Fin Q.labels) → Fin ps'.length → Fin Q.labels)
    (hd : ∀ (y : Fin psp.length → Fin Q.labels) (z : Fin ps.length → Fin Q.labels),
      (∀ i c, forcedFin sp.2 i = some c → y i = c) →
      (∀ (i : Fin ps.length) (hi : emb i.val < psp.length), y ⟨emb i.val, hi⟩ = z i) →
      liftSum A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le ρ₀ Ep psp (List.ofFn y) ≠ 0 →
      ∀ (j : Fin ps'.length) (p : Fin psp.length), srcFin (N := ps.length) s.1 j = none →
        srcFin sp.1 j = some p → y p = pv z j)
    (z : Fin ps.length → Fin Q.labels) (hz : ∀ i c, forcedFin s.2 i = some c → z i = c)
    (t : Fin ps'.length → Fin Q.labels) (ht : ∀ j i, srcFin s.1 j = some i → t j = z i)
    (hne : ∃ j, srcFin (N := ps.length) s.1 j = none ∧ t j ≠ pv z j) :
    liftSum A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le ρ₀ E' ps' (List.ofFn t) = 0 := by
  obtain ⟨E₁, ps₁, hE₁, hls, hlf, -, -⟩ := hm E ps hE
  rw [hE'] at hE₁
  simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hE₁
  obtain ⟨rfl, rfl⟩ := hE₁
  obtain ⟨E₂, ps₂, hE₂, hlsp, hlfp, -, -⟩ := hmp Ep psp hEp
  rw [hE'] at hE₂
  simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hE₂
  obtain ⟨rfl, rfl⟩ := hE₂
  obtain ⟨j₀, hj₀, hne₀⟩ := hne
  obtain ⟨y, hyf, hyt, hyz⟩ := href.extendTuple (N := ps.length) (Np := psp.length) (M := ps'.length) hlf hlfp
    (by rw [← href.len]; exact hlsp) (t j₀) z hz t ht
  have hall := allKept_of_ref href
  have hkv : keptVals sp.1 (List.ofFn y) = List.ofFn t :=
    keptVals_ofFn_eq sp.1 hlsp hall y t hyt (fun o ho p hp => by rw [← hlfp]; exact src_lt_of_ref href o ho p hp)
  have hforced : ForcedOK sp.2 (List.ofFn y) := (forcedOK_ofFn_iff sp.2 hlfp y).mpr hyf
  have heq := liftSum_eq_of_matchAt_allKept hmp hEp hE' hall (List.ofFn y) (by simp) hforced ρ₀
  rw [hkv] at heq
  rw [← heq]
  by_contra hnz
  have hj₀' : s.1[j₀.val]? = some none := by
    unfold srcFin at hj₀
    have hjl : j₀.val < s.1.length := by have := j₀.isLt; omega
    rw [List.getElem?_eq_getElem hjl] at hj₀ ⊢
    cases hs : s.1[j₀.val] with
    | none => rfl
    | some i =>
        rw [hs] at hj₀
        simp only [Option.bind_some] at hj₀
        have hi := href.bound j₀.val i (by rw [List.getElem?_eq_getElem hjl, hs])
        rw [hlf] at hi
        simp [hi] at hj₀
  obtain ⟨p, hp, hpl, -, -⟩ := href.added j₀.val hj₀'
  have hpl' : p < psp.length := by rw [← hlfp]; exact hpl
  have hsp : srcFin sp.1 j₀ = some ⟨p, hpl'⟩ := by simp [srcFin, hp, hpl']
  have e1 := hd y z hyf hyz hnz j₀ ⟨p, hpl'⟩ hj₀ hsp
  have e2 := hyt j₀ ⟨p, hpl'⟩ hsp
  exact hne₀ (e2.symm.trans e1)

/-- **The rank of an added position**: the number of added positions before the private position `j`. The added
readers of the evaluation expression, in the order of their positions, stand at the target legs read backwards of
`D⁺` in the order of the leaves. -/
def addedRank (src : List (Option ℕ)) (j : ℕ) : ℕ := ((src.take j).filter fun o => o.isNone).length

theorem addedRank_lt {src : List (Option ℕ)} {j : ℕ} (hj : src[j]? = some none) :
    addedRank src j < (src.filter fun o => o.isNone).length := by
  unfold addedRank
  have hjl : j < src.length := (List.getElem?_eq_some_iff.mp hj).1
  have e : src = src.take j ++ src.drop j := (List.take_append_drop j src).symm
  have hd : (src.drop j)[0]? = some none := by rw [List.getElem?_drop, Nat.add_zero]; exact hj
  conv_rhs => rw [e]
  rw [List.filter_append, List.length_append]
  obtain ⟨x, rest, hx⟩ : ∃ x rest, src.drop j = x :: rest := by
    cases h : src.drop j with
    | nil => rw [h] at hd; cases hd
    | cons x rest => exact ⟨x, rest, rfl⟩
  rw [hx] at hd ⊢
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hd
  subst hd
  simp

end Ref

end SymPlGH.Paper.Section14Record
