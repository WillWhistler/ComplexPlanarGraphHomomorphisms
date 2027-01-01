module

public import SymPlGH.Paper.Section14RecordMoveM2InvRunExprs
public import SymPlGH.Paper.Section14RecordMoveWBStagesCups

/-!
# The content of the face of `ra` after the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

The contraction places the cup of the string `Y` of the moved interval into the content of the face of `ra`, as the
nested cups of its pieces (`cupChain`). The nested cups are one cup: the cup of `u₁ u₂` against `v₂ v₁` is the cup of
`u₂` against `v₂` times the cup of `u₁` against `v₁` (`cupLen_nest`). So the last node of the chain reads, at an index
list cut after the letter `i` of the chain into `u` and `v` of the length of `Y`, the cup of `u` against `v` times the
old content on the rest (`cupChain_value`). After the contraction the old nodes keep their values, and the content of
the face of `ra` is this cup over the old content (`m2Core_cupContent`).

The contents are compared through labellings of the legs: a map `R` on the reading `rd` of a face has the content
`c` on the list of legs `N` when `R` at every labelling `ℓ` of the legs of `rd` is `c` at the labelling of `N`
(`LabelMatch`); for a reading that is `N` rotated this is the match of the content in `FaceMatch`
(`labelMatch_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Nested cups -/

/-- The cup of length `n` on a list cut after `n` entries. -/
theorem cupLen_append {n : ℕ} {u v : List ℕ} (hu : u.length = n) :
    cupLen n (u ++ v) = if v = u.reverse then 1 else 0 := by
  subst hu
  simp only [cupLen, List.drop_left, List.take_left]

/-- **Two nested cups are one cup**: the cup of `u₁ u₂` against `v₂ v₁` is the cup of `u₂` against `v₂` times the cup
of `u₁` against `v₁`. -/
theorem cupLen_nest {u₁ u₂ v₁ v₂ : List ℕ} (h₁ : v₁.length = u₁.length) (h₂ : v₂.length = u₂.length) :
    cupLen (u₁.length + u₂.length) (u₁ ++ u₂ ++ (v₂ ++ v₁)) =
      cupLen u₂.length (u₂ ++ v₂) * cupLen u₁.length (u₁ ++ v₁) := by
  rw [cupLen_append (by simp), cupLen_append rfl, cupLen_append rfl, List.reverse_append]
  have e : v₂ ++ v₁ = u₂.reverse ++ u₁.reverse ↔ v₂ = u₂.reverse ∧ v₁ = u₁.reverse :=
    ⟨fun h => List.append_inj h (by rw [List.length_reverse, h₂]), fun h => by rw [h.1, h.2]⟩
  by_cases ha : v₂ = u₂.reverse <;> by_cases hb : v₁ = u₁.reverse <;> simp [e, ha, hb]

theorem nodesLetters_take_succ (ws : WordProgram) (ps : List ℕ) (k : ℕ) (hk : k < ps.length) :
    nodesLetters ws (ps.take (k + 1)) = nodesLetters ws (ps.take k) + (ws.word ps[k]).length := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [nodesLetters, Option.toList, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

/-- The node below the `k`-th cup of a chain written from `n` on `a`. -/
def chainBase (a n k : ℕ) : ℕ := if k = 0 then a else n + k - 1

theorem cupChainTop_eq_chainBase (ps : List ℕ) (a n : ℕ) : cupChainTop ps a n = chainBase a n ps.length := by
  unfold cupChainTop chainBase
  by_cases h : ps = []
  · simp [h]
  · simp [h, List.length_eq_zero_iff]

/-- **The value of a chain of nested cups**: when the nodes from `n` are the cups of the nodes `ps` placed at `i`
plus the letters before them, each on the node before (the first on `a < n`), then the node after `k` cups reads,
at an index list `pre ++ u ++ v ++ c` cut after `i` letters into `u` and `v` of the letters of the first `k` nodes,
the cup of `u` against `v` times the value of `a` at `pre ++ c`. -/
theorem cupChain_value (K : RecordKit) (r : Record) (ps : List ℕ) (a n i : ℕ) (ha : a < n)
    (hchain : ∀ k (hk : k < ps.length), ∃ hi : n + k < r.exprs.length, r.exprs[n + k] =
      .placeCup ps[k] (chainBase a n k) (i + nodesLetters r.program (ps.take k))) :
    ∀ k ≤ ps.length, ∀ pre u v c : List ℕ, pre.length = i → u.length = nodesLetters r.program (ps.take k) →
      v.length = u.length →
      (nodeValue K r (chainBase a n k)).f (pre ++ u ++ v ++ c) [] =
        cupLen u.length (u ++ v) * (nodeValue K r a).f (pre ++ c) [] := by
  intro k
  induction k with
  | zero =>
    intro _ pre u v c _ hu hv
    have hu0 : u = [] := List.length_eq_zero_iff.mp (by simpa [nodesLetters] using hu)
    have hv0 : v = [] := List.length_eq_zero_iff.mp (by rw [hv, hu0]; rfl)
    subst hu0 hv0
    simp [chainBase, cupLen]
  | succ k ih =>
    intro hk pre u v c hpre hu hv
    have hk' : k < ps.length := hk
    obtain ⟨hi, he⟩ := hchain k hk'
    have hbelow : chainBase a n k < n + k := by unfold chainBase; split <;> omega
    have hnode : chainBase a n (k + 1) = n + k := by simp [chainBase]
    rw [hnode, nodeValue_placeCup_at hi he hbelow, insertOut_cupOf_f]
    set W := r.program.word ps[k]
    set L := nodesLetters r.program (ps.take k)
    have hL : u.length = L + W.length := by rw [hu, nodesLetters_take_succ _ _ _ hk']
    -- the cut of `u` and `v`
    set u₁ := u.take L
    set u₂ := u.drop L
    set v₂ := v.take W.length
    set v₁ := v.drop W.length
    have hu₁ : u₁.length = L := by simp [u₁]; omega
    have hu₂ : u₂.length = W.length := by simp [u₂]; omega
    have hv₂ : v₂.length = W.length := by simp [v₂]; omega
    have hv₁ : v₁.length = L := by simp [v₁]; omega
    have eu : u = u₁ ++ u₂ := (List.take_append_drop L u).symm
    have ev : v = v₂ ++ v₁ := (List.take_append_drop W.length v).symm
    have eo : pre ++ u ++ v ++ c = (pre ++ u₁) ++ ((u₂ ++ v₂) ++ (v₁ ++ c)) := by
      rw [eu, ev]; simp only [List.append_assoc]
    have l₁ : (pre ++ u₁).length = i + L := by simp [hpre, hu₁]
    have l₂ : (u₂ ++ v₂).length = 2 * W.length := by simp [hu₂, hv₂]; omega
    have e3 : (pre ++ u₁ ++ ((u₂ ++ v₂) ++ (v₁ ++ c))).drop (i + L + 2 * W.length) = v₁ ++ c := by
      rw [show i + L + 2 * W.length = (pre ++ u₁ ++ (u₂ ++ v₂)).length by simp [hpre, hu₁, hu₂, hv₂]; omega,
        show pre ++ u₁ ++ ((u₂ ++ v₂) ++ (v₁ ++ c)) = (pre ++ u₁ ++ (u₂ ++ v₂)) ++ (v₁ ++ c) by simp]
      exact List.drop_left
    rw [eo, List.drop_left' l₁, List.take_left' l₂, List.take_left' l₁, e3]
    have ih' := ih (by omega) pre u₁ v₁ c hpre hu₁ (by rw [hv₁, hu₁])
    rw [show pre ++ u₁ ++ (v₁ ++ c) = pre ++ u₁ ++ v₁ ++ c by simp, ih', eu, ev]
    have hnest := cupLen_nest (u₁ := u₁) (u₂ := u₂) (v₁ := v₁) (v₂ := v₂) (by rw [hv₁, hu₁])
      (by rw [hv₂, hu₂])
    rw [List.length_append, hnest, hu₂, ← mul_assoc]

/-! ## The content after the contraction -/

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-- **The old contents after the contraction**: a node of the old expressions keeps its content. -/
theorem m2Core_contentMap_old (hK : K.DetachedLocal) (hI : RunInvCore K r) (h : m2Core r d = some r') {node : ℕ}
    (hn : node < r.exprs.length) : contentMap K r' node = contentMap K r node := by
  funext l
  simp only [contentMap]
  rw [nodeValue_extend hK (m2Core_extends h) hI.backward hI.exprsBelow node hn]

/-- **The content of the face of `ra` after the contraction**: at an index list cut after the letter of the cut into
`u` and `v` of the letters of the pieces, the cup of `u` against `v` times the old content at the rest. -/
theorem m2Core_cupContent (hK : K.DetachedLocal) (hI : RunInvCore K r) (h : m2Core r d = some r')
    (hface : ∃ f ∈ r.faces, r.m2Ra d ∈ f.1) (pre u v c : List ℕ) (hpre : pre.length = r.m2Pos d)
    (hu : u.length = nodesLetters r'.program (r.m2Pn d)) (hv : v.length = u.length) :
    contentMap K r' (cupChainTop (r.m2Pn d) (r.m2CupFace d).2.2 r.exprs.length) (pre ++ u ++ v ++ c) =
      cupLen u.length (u ++ v) * contentMap K r (r.m2CupFace d).2.2 (pre ++ c) := by
  have hc := (m2_content_facts hI hface).1
  have hchain : ∀ k (hk : k < (r.m2Pn d).length), ∃ hi : r.exprs.length + k < r'.exprs.length,
      r'.exprs[r.exprs.length + k] = .placeCup (r.m2Pn d)[k] (chainBase (r.m2CupFace d).2.2 r.exprs.length k)
        (r.m2Pos d + nodesLetters r'.program ((r.m2Pn d).take k)) := by
    intro k hk
    obtain ⟨hi, he⟩ := m2Core_getElem_first h k hk
    exact ⟨hi, by rw [he]; rfl⟩
  have hv := cupChain_value K r' (r.m2Pn d) _ _ _ hc hchain (r.m2Pn d).length le_rfl pre u v c hpre
    (by rw [hu, List.take_length]) hv
  simp only [contentMap]
  rw [cupChainTop_eq_chainBase, hv, nodeValue_extend hK (m2Core_extends h) hI.backward hI.exprsBelow _ hc]

/-! ## Contents through labellings -/

/-- **A map on a reading has a content on a list of legs**: at every labelling `ℓ` of the legs valid for the letters
of `N`, the map at the legs of the reading labelled by `ℓ` is the content at `N` labelled by `ℓ`. -/
def LabelMatch (dim : ℕ → ℕ) (ltr : ℕ → Letter) (N : List ℕ) (rd : List Decision.Even.Open.Item) (R : List ℕ → ℂ)
    (c : List ℕ → ℂ) : Prop :=
  ∀ ℓ : ℕ → ℕ, Valid dim (N.map ltr) (N.map ℓ) → R ((itemLegs rd).map ℓ) = c (N.map ℓ)

theorem itemLegs_map_inl_rotate (N : List ℕ) (t : ℕ) :
    itemLegs ((N.map (Sum.inl : ℕ → Decision.Even.Open.Item)).rotate t) = N.rotate t := by
  rw [← List.map_rotate]
  exact itemLegs_map_inl _

/-- A list of legs without repetition labelled by the entries of an index list of its length is that index list. -/
theorem map_getD_idxOf_cup {N l : List ℕ} (hN : N.Nodup) (hl : l.length = N.length) :
    N.map (fun n => l.getD (N.idxOf n) 0) = l := by
  apply List.ext_getElem (by simp [hl])
  intro k h₁ h₂
  simp only [List.getElem_map]
  rw [hN.idxOf_getElem k (by simpa using h₁), List.getD_eq_getElem _ _ h₂]

/-- **The match of a content in `FaceMatch` through labellings**: for a reading that is the list of legs `N` (without
repetition) rotated by `t`, the map at every valid index list rotated by `t` is the content exactly when the map has
the content through labellings. -/
theorem labelMatch_iff {dim : ℕ → ℕ} {ltr : ℕ → Letter} {N : List ℕ} {rd : List Decision.Even.Open.Item}
    {R c : List ℕ → ℂ} {t : ℕ}
    (hrd : rd = (N.map (Sum.inl : ℕ → Decision.Even.Open.Item)).rotate t) (hN : N.Nodup) :
    LabelMatch dim ltr N rd R c ↔ ∀ l : List ℕ, Valid dim (N.map ltr) l → R (l.rotate t) = c l := by
  have hlegs : itemLegs rd = N.rotate t := by rw [hrd, itemLegs_map_inl_rotate]
  constructor
  · intro h l hl
    have hlen : l.length = N.length := by simpa using hl.length_eq.symm
    have e := map_getD_idxOf_cup hN hlen
    have := h (fun n => l.getD (N.idxOf n) 0) (by rw [e]; exact hl)
    rwa [hlegs, List.map_rotate, e] at this
  · intro h ℓ hℓ
    rw [hlegs, List.map_rotate]
    exact h _ hℓ

/-- **A content kept**: the same legs, the same labelled map. -/
theorem LabelMatch.congr {dim : ℕ → ℕ} {ltr : ℕ → Letter} {N : List ℕ} {rd rd' : List Decision.Even.Open.Item}
    {R R' c c' : List ℕ → ℂ} (h : LabelMatch dim ltr N rd R c)
    (hR : ∀ ℓ : ℕ → ℕ, R' ((itemLegs rd').map ℓ) = R ((itemLegs rd).map ℓ)) (hc : ∀ l, c' l = c l) :
    LabelMatch dim ltr N rd' R' c' := fun ℓ hℓ => by rw [hR, hc, h ℓ hℓ]

/-- An index list valid for a word with a block inserted, without the block. -/
theorem valid_remove_mid {dim : ℕ → ℕ} {w₁ w₂ w₃ : Word} {l₁ l₂ l₃ : List ℕ} (h₁ : l₁.length = w₁.length)
    (h₂ : l₂.length = w₂.length) (h : Valid dim (w₁ ++ w₂ ++ w₃) (l₁ ++ l₂ ++ l₃)) :
    Valid dim (w₁ ++ w₃) (l₁ ++ l₃) := by
  obtain ⟨h12, h3⟩ := valid_append_iff.mp h
  have e12 : (l₁ ++ l₂ ++ l₃).take (w₁ ++ w₂).length = l₁ ++ l₂ := List.take_left' (by simp [h₁, h₂])
  have e3 : (l₁ ++ l₂ ++ l₃).drop (w₁ ++ w₂).length = l₃ := List.drop_left' (by simp [h₁, h₂])
  rw [e12] at h12
  rw [e3] at h3
  obtain ⟨h1', -⟩ := valid_append_iff.mp h12
  rw [List.take_left' h₁] at h1'
  exact valid_append_iff.mpr ⟨by rw [List.take_left' h₁]; exact h1', by rw [List.drop_left' h₁]; exact h3⟩

/-- **A content with a cup inserted**: when the new map is the old one times the cup joining `yf` to `ys`, the new
legs are `P ++ yf ++ ys.reverse ++ S` for the old legs `P ++ S`, and the new content at them is the cup on the block
times the old content, the new map has the new content. -/
theorem LabelMatch.insertCup {dim : ℕ → ℕ} {ltr : ℕ → Letter} {P S yf ys : List ℕ}
    {rd rd' : List Decision.Even.Open.Item}
    {R R' c c' : List ℕ → ℂ} (h : LabelMatch dim ltr (P ++ S) rd R c) (hlen : ys.length = yf.length)
    (hR : ∀ ℓ : ℕ → ℕ, R' ((itemLegs rd').map ℓ) = R ((itemLegs rd).map ℓ) * joinVal yf ys ℓ)
    (hc : ∀ p u v s : List ℕ, p.length = P.length → u.length = yf.length → v.length = u.length →
      c' (p ++ u ++ v ++ s) = cupLen u.length (u ++ v) * c (p ++ s)) :
    LabelMatch dim ltr (P ++ (yf ++ ys.reverse) ++ S) rd' R' c' := by
  intro ℓ hℓ
  have hv : Valid dim ((P ++ S).map ltr) ((P ++ S).map ℓ) := by
    simp only [List.map_append] at hℓ ⊢
    exact valid_remove_mid (by simp) (by simp) hℓ
  rw [hR, h ℓ hv]
  have e : (P ++ (yf ++ ys.reverse) ++ S).map ℓ = P.map ℓ ++ yf.map ℓ ++ ys.reverse.map ℓ ++ S.map ℓ := by
    simp [List.append_assoc]
  rw [e, hc _ _ _ _ (by simp) (by simp) (by simp [hlen]), List.map_append, List.length_map]
  rw [show yf.map ℓ ++ ys.reverse.map ℓ = (yf ++ ys.reverse).map ℓ by simp, cupVal_join]
  ring

end SymPlGH.Paper.Section14Record
