module

public import SymPlGH.Paper.Section14RecordPlusEntryBridgePairs
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeRoot

/-!
# A refinement of the sites of a comparison (Lemma 14.37)

Two sites `s`, `sp` of comparisons with the same private expression **refine** each other along a map `emb` of the
public variables (`SiteRef`) when every kept private variable of `s` is kept in `sp` from the image of its source,
every added private variable of `s` is kept in `sp` from a new public variable (unforced, outside the image, one per
added variable), and the public variables of `s` go injectively to public variables of `sp` with the same forced
values. Refinement passes to concatenated sites (`SiteRef.cat`). A public tuple of `s` with its forced values and
private values agreeing with it at the kept positions extend to a public tuple of `sp` with its forced values whose
kept values are the private values (`SiteRef.extendTuple`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

variable {d : ℕ}

/-- **The sites `sp` refine the sites `s` along `emb`.** -/
structure SiteRef (s sp : List (Option ℕ) × List (Option (Fin d))) (emb : ℕ → ℕ) : Prop where
  bound : ∀ (j i : ℕ), s.1[j]? = some (some i) → i < s.2.length
  len : sp.1.length = s.1.length
  kept : ∀ (j i : ℕ), s.1[j]? = some (some i) → sp.1[j]? = some (some (emb i))
  added : ∀ (j : ℕ), s.1[j]? = some none → ∃ p, sp.1[j]? = some (some p) ∧ p < sp.2.length ∧
    sp.2[p]? = some none ∧ ∀ i < s.2.length, emb i ≠ p
  addedInj : ∀ (j j' p : ℕ), s.1[j]? = some none → s.1[j']? = some none → sp.1[j]? = some (some p) →
    sp.1[j']? = some (some p) → j = j'
  embLt : ∀ i < s.2.length, emb i < sp.2.length
  embForced : ∀ i < s.2.length, sp.2[emb i]? = s.2[i]?
  embInj : ∀ (i i' : ℕ), i < s.2.length → i' < s.2.length → emb i = emb i' → i = i'

namespace SiteRef

theorem ofAllKept (s : List (Option ℕ) × List (Option (Fin d))) (hb : ∀ (j i : ℕ), s.1[j]? = some (some i) → i < s.2.length)
    (hn : ∀ o ∈ s.1, o ≠ none) : SiteRef s s id where
  bound := hb
  len := rfl
  kept _ _ h := h
  added j h := absurd h (fun h' => hn none (List.mem_of_getElem? h') rfl)
  addedInj j _ _ h := absurd h (fun h' => hn none (List.mem_of_getElem? h') rfl)
  embLt _ h := h
  embForced _ _ := rfl
  embInj _ _ _ _ h := h

theorem getElem?_shiftSrc (k : ℕ) (l : List (Option ℕ)) (j : ℕ) :
    (shiftSrc k l)[j]? = (l[j]?).map (Option.map (· + k)) := by
  simp [shiftSrc]

theorem shiftSrc_some {k : ℕ} {l : List (Option ℕ)} {j i : ℕ} (h : (shiftSrc k l)[j]? = some (some i)) :
    ∃ i', l[j]? = some (some i') ∧ i = i' + k := by
  rw [getElem?_shiftSrc] at h
  cases hl : l[j]? with
  | none => rw [hl] at h; cases h
  | some o =>
      rw [hl] at h
      cases o with
      | none => simp at h
      | some i' => simp at h; exact ⟨i', rfl, h.symm⟩

theorem shiftSrc_none {k : ℕ} {l : List (Option ℕ)} {j : ℕ} (h : (shiftSrc k l)[j]? = some none) :
    l[j]? = some none := by
  rw [getElem?_shiftSrc] at h
  cases hl : l[j]? with
  | none => rw [hl] at h; cases h
  | some o => rw [hl] at h; cases o <;> simp_all

/-- The map of the public variables of concatenated sites. -/
def catEmb (na na' : ℕ) (ea eb : ℕ → ℕ) (i : ℕ) : ℕ := if i < na then ea i else na' + eb (i - na)

/-- **Refinement passes to concatenated sites.** -/
theorem cat {a ap b bp : List (Option ℕ) × List (Option (Fin d))} {ea eb : ℕ → ℕ} (ha : SiteRef a ap ea)
    (hb : SiteRef b bp eb) : SiteRef (catSites a b) (catSites ap bp) (catEmb a.2.length ap.2.length ea eb) := by
  have lenA := ha.len
  -- entries of the concatenated source lists
  have splitS : ∀ (x y : List (Option ℕ)) (k j : ℕ), (x ++ shiftSrc k y)[j]? =
      if j < x.length then x[j]? else (shiftSrc k y)[j - x.length]? := by
    intro x y k j
    split_ifs with h
    · exact List.getElem?_append_left h
    · exact List.getElem?_append_right (by omega)
  have splitF : ∀ (x y : List (Option (Fin d))) (p : ℕ), (x ++ y)[p]? =
      if p < x.length then x[p]? else y[p - x.length]? := by
    intro x y p
    split_ifs with h
    · exact List.getElem?_append_left h
    · exact List.getElem?_append_right (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i h
    simp only [catSites, List.length_append] at h ⊢
    rw [splitS] at h
    split_ifs at h with hj
    · have := ha.bound j i h; omega
    · obtain ⟨i', h', rfl⟩ := shiftSrc_some h
      have := hb.bound _ i' h'; omega
  · simp [catSites, shiftSrc, lenA, hb.len]
  · intro j i h
    simp only [catSites] at h ⊢
    rw [splitS] at h ⊢
    rw [lenA]
    split_ifs at h ⊢ with hj
    · have hi := ha.bound j i h
      rw [ha.kept j i h]
      simp [catEmb, hi]
    · obtain ⟨i', h', rfl⟩ := shiftSrc_some h
      rw [getElem?_shiftSrc, hb.kept _ i' h']
      simp [catEmb, Nat.add_comm]
  · intro j h
    simp only [catSites, List.length_append] at h ⊢
    rw [splitS] at h ⊢
    rw [lenA]
    split_ifs at h ⊢ with hj
    · obtain ⟨p, hp, hpl, hpf, hpe⟩ := ha.added j h
      refine ⟨p, hp, by omega, ?_, ?_⟩
      · rw [splitF, if_pos hpl]; exact hpf
      · intro i hi e
        simp only [catEmb] at e
        split_ifs at e with hia
        · exact hpe i hia e
        · omega
    · obtain ⟨p, hp, hpl, hpf, hpe⟩ := hb.added _ (shiftSrc_none h)
      refine ⟨p + ap.2.length, by rw [getElem?_shiftSrc, hp]; rfl, by omega, ?_, ?_⟩
      · rw [splitF, if_neg (by omega), show p + ap.2.length - ap.2.length = p by omega]; exact hpf
      · intro i hi e
        simp only [catEmb] at e
        split_ifs at e with hia
        · have := ha.embLt i hia; omega
        · exact hpe (i - a.2.length) (by omega) (by omega)
  · intro j j' p h h' hp hp'
    simp only [catSites] at h h' hp hp'
    rw [splitS] at h h' hp hp'
    rw [lenA] at hp hp'
    split_ifs at h h' hp hp' with hj hj'
    · exact ha.addedInj j j' p h h' hp hp'
    · obtain ⟨q, hq, hql, -, -⟩ := ha.added j h
      rw [hq] at hp; cases hp
      obtain ⟨q', hq', -, -, -⟩ := hb.added _ (shiftSrc_none h')
      rw [getElem?_shiftSrc, hq'] at hp'
      simp at hp'; omega
    · obtain ⟨q, hq, hql, -, -⟩ := ha.added j' h'
      rw [hq] at hp'; cases hp'
      obtain ⟨q', hq', -, -, -⟩ := hb.added _ (shiftSrc_none h)
      rw [getElem?_shiftSrc, hq'] at hp
      simp at hp; omega
    · obtain ⟨q, hq, -, -, -⟩ := hb.added _ (shiftSrc_none h)
      obtain ⟨q', hq', -, -, -⟩ := hb.added _ (shiftSrc_none h')
      rw [getElem?_shiftSrc, hq] at hp
      rw [getElem?_shiftSrc, hq'] at hp'
      simp at hp hp'
      have e := hb.addedInj _ _ q (shiftSrc_none h) (shiftSrc_none h') hq (by rw [hq']; congr 2; omega)
      omega
  · intro i hi
    simp only [catSites, List.length_append, catEmb] at hi ⊢
    split_ifs with hia
    · have := ha.embLt i hia; omega
    · have := hb.embLt (i - a.2.length) (by omega); omega
  · intro i hi
    simp only [catSites, List.length_append, catEmb] at hi ⊢
    split_ifs with hia
    · rw [splitF, if_pos (ha.embLt i hia), splitF, if_pos hia]; exact ha.embForced i hia
    · rw [splitF, if_neg (by omega), splitF, if_neg hia, show ap.2.length + eb (i - a.2.length) - ap.2.length =
        eb (i - a.2.length) by omega]
      exact hb.embForced _ (by omega)
  · intro i i' hi hi' e
    simp only [catSites, List.length_append, catEmb] at hi hi' e
    split_ifs at e with h1 h2 h2
    · exact ha.embInj i i' h1 h2 e
    · have := ha.embLt i h1; omega
    · have := ha.embLt i' h2; omega
    · have := hb.embInj (i - a.2.length) (i' - a.2.length) (by omega) (by omega) (by omega); omega

open Classical in
/-- **A public tuple extends along a refinement**: a public tuple `z` of `s` with its forced values and private values
`t` agreeing with it at the kept positions give a public tuple of `sp` with its forced values, equal to `z` along
`emb` and to `t` at the sources of all private positions. -/
theorem extendTuple {s sp : List (Option ℕ) × List (Option (Fin d))} {emb : ℕ → ℕ} (h : SiteRef s sp emb)
    {N Np M : ℕ} (hN : s.2.length = N) (hNp : sp.2.length = Np) (hM : s.1.length = M) (d0 : Fin d)
    (z : Fin N → Fin d) (hz : ∀ i c, forcedFin s.2 i = some c → z i = c)
    (t : Fin M → Fin d) (ht : ∀ j i, srcFin s.1 j = some i → t j = z i) :
    ∃ y : Fin Np → Fin d, (∀ i c, forcedFin sp.2 i = some c → y i = c) ∧
      (∀ (j : Fin M) (p : Fin Np), srcFin sp.1 j = some p → y p = t j) ∧
      ∀ (i : Fin N) (hi : emb i.val < Np), y ⟨emb i.val, hi⟩ = z i := by
  subst hN hNp hM
  let y : Fin sp.2.length → Fin d := fun p =>
    if hp : ∃ i : Fin s.2.length, emb i.val = p.val then z (Classical.choose hp)
    else if hq : ∃ j : Fin s.1.length, s.1[j.val]? = some none ∧ sp.1[j.val]? = some (some p.val) then
      t (Classical.choose hq)
    else ((sp.2[p.val]?).bind id).getD d0
  have yemb : ∀ (i : Fin s.2.length) (hi : emb i.val < sp.2.length), y ⟨emb i.val, hi⟩ = z i := by
    intro i hi
    have hp : ∃ i' : Fin s.2.length, emb i'.val = emb i.val := ⟨i, rfl⟩
    simp only [y, dif_pos hp]
    congr 1
    exact Fin.ext (h.embInj _ _ (Classical.choose hp).isLt i.isLt (Classical.choose_spec hp))
  refine ⟨y, ?_, ?_, yemb⟩
  · intro p c hc
    have hpc : sp.2[p.val]? = some (some c) := by
      unfold forcedFin at hc
      cases hf : sp.2[p.val]? with
      | none => rw [hf] at hc; cases hc
      | some o => rw [hf] at hc; cases o <;> simp_all
    by_cases hp : ∃ i : Fin s.2.length, emb i.val = p.val
    · obtain ⟨i, hi⟩ := hp
      have e : p = ⟨emb i.val, by rw [hi]; exact p.isLt⟩ := Fin.ext hi.symm
      rw [e, yemb]
      apply hz
      have := h.embForced i.val i.isLt
      rw [hi, hpc, List.getElem?_eq_getElem i.isLt] at this
      simp only [Option.some.injEq] at this
      simp [forcedFin, ← this]
    · by_cases hq : ∃ j : Fin s.1.length, s.1[j.val]? = some none ∧ sp.1[j.val]? = some (some p.val)
      · obtain ⟨j, hj, hjp⟩ := hq
        obtain ⟨q, hq, -, hqf, -⟩ := h.added j.val hj
        rw [hjp] at hq; cases hq
        rw [hpc] at hqf; cases hqf
      · simp only [y, dif_neg hp, dif_neg hq, hpc]; rfl
  · intro j p hjp
    have hsp : sp.1[j.val]? = some (some p.val) := by
      unfold srcFin at hjp
      cases hs : sp.1[j.val]? with
      | none => rw [hs] at hjp; cases hjp
      | some o =>
          rw [hs] at hjp
          cases o with
          | none => cases hjp
          | some q =>
              simp only [Option.bind_some] at hjp
              split_ifs at hjp with hq
              cases hjp; rfl
    have hjl : j.val < s.1.length := j.isLt
    cases hs : s.1[j.val]? with
    | none => rw [List.getElem?_eq_getElem hjl] at hs; cases hs
    | some o =>
        cases o with
        | some i =>
            have hk := h.kept j.val i hs
            rw [hsp] at hk
            have hi := h.bound j.val i hs
            have hpe : p.val = emb i := by simpa using hk
            have e : p = ⟨emb (⟨i, hi⟩ : Fin s.2.length).val, by have := h.embLt i hi; omega⟩ :=
              Fin.ext hpe
            rw [e, yemb]
            symm
            apply ht
            unfold srcFin
            rw [hs]
            simp [hi]
        | none =>
            obtain ⟨q, hq, -, -, hqe⟩ := h.added j.val hs
            rw [hsp] at hq; cases hq
            have hp : ¬ ∃ i : Fin s.2.length, emb i.val = p.val := fun ⟨i, hi⟩ => hqe i.val i.isLt hi
            have hq' : ∃ j' : Fin s.1.length, s.1[j'.val]? = some none ∧ sp.1[j'.val]? = some (some p.val) :=
              ⟨j, hs, hsp⟩
            simp only [y, dif_neg hp, dif_pos hq']
            congr 1
            obtain ⟨h1, h2⟩ := Classical.choose_spec hq'
            exact Fin.ext (h.addedInj _ _ p.val h1 hs h2 hsp)

end SiteRef

end SymPlGH.Paper.Section14Record
