module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.PinWords
public import SymPlGH.Problem.CaiChen.CaiChenClosedRecordFamily

/-!
# The record family of a resolution step

Theorem 15.22 (the closure satisfies the table lemma on the product code), the pin convention
(the iterated COPY feeds every occurrence, the counit closing an unused variable) and Lemma 12.1.

The pin-evaluation functions (`pinFunctions`) form a closed record family over the product code.
A representation of a function by a word of slots (`Rep`) can be changed: products concatenate
words (`Rep.mul`), reindexing renames variables (`Rep.reindex`), and every representation has a
normal form on the canonical word with one slot per variable and resolved type (`Rep.canonical`):
counits append the canonical word, then each further slot is fed by the COPY of its canonical slot
and a graded move.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Resolved

open Matrix Moves KronLaws
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K} {m : Fin S.types → ℕ}
  (q : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t])

/-- The pin tensor of a concatenation is the Kronecker product of the pin tensors. -/
theorem pinsOf_append {n : ℕ} (z : Fin n → Fin (labelCount m)) :
    ∀ (ts : List (Fin S.types)) (pos : List (Fin n)), pos.length = ts.length →
      ∀ (ts' : List (Fin S.types)) (pos' : List (Fin n)),
        pinsOf q z (ts ++ ts') (pos ++ pos') = siteKron (pinsOf q z ts pos) (pinsOf q z ts' pos')
  | [], [], _, ts', pos' => (siteKron_nil_left _).symm
  | [], _ :: _, h, _, _ => absurd h (by simp)
  | _ :: _, [], h, _, _ => absurd h (by simp)
  | t :: ts, i :: pos, h, ts', pos' => by
    have ih := pinsOf_append z ts pos (by simpa using h) ts' pos'
    change siteKron (pinVal q t (z i)) (pinsOf q z (ts ++ ts') (pos ++ pos')) =
      siteKron (siteKron (pinVal q t (z i)) (pinsOf q z ts pos)) (pinsOf q z ts' pos')
    rw [ih, Pins.kron_assoc_single]

/-- Relabelling the positions of a pin tensor relabels its labels. -/
theorem pinsOf_map {n n' : ℕ} (index : Fin n → Fin n') (a : Fin n' → Fin (labelCount m)) :
    ∀ (ts : List (Fin S.types)) (pos : List (Fin n)),
      pinsOf q a ts (pos.map index) = pinsOf q (a ∘ index) ts pos
  | [], _ => rfl
  | t :: ts, [] => by
    change siteKron (siteUnit t) (pinsOf q a ts []) = siteKron (siteUnit t) (pinsOf q (a ∘ index) ts [])
    rw [show pinsOf q a ts [] = pinsOf q (a ∘ index) ts [] from pinsOf_map index a ts []]
  | t :: ts, i :: pos => by
    change siteKron (pinVal q t (a (index i))) (pinsOf q a ts (pos.map index)) =
      siteKron (pinVal q t (a (index i))) (pinsOf q (a ∘ index) ts pos)
    rw [pinsOf_map index a ts pos]

/-- The value of a closed tensor on a vector. -/
def evalAt {ts : List (Fin S.types)} (g : SiteTensor L S ts []) (v : SiteTensor L S [] ts) : L.K :=
  (g * v) () ()

/-- Evaluation of Kronecker products factors. -/
theorem evalAt_kron {ts ts' : List (Fin S.types)} (g : SiteTensor L S ts []) (g' : SiteTensor L S ts' [])
    (v : SiteTensor L S [] ts) (v' : SiteTensor L S [] ts') :
    evalAt (siteKron g g' : SiteTensor L S (ts ++ ts') []) (siteKron v v') = evalAt g v * evalAt g' v' := by
  unfold evalAt
  rw [siteKron_mul_siteKron]
  rfl

variable (P : ActualCollection L S conj)

/-- A representation of a function of labels by a word of slots: a multiple of the value of a member
of `P` on the pins of the word. -/
def Rep {n : ℕ} (f : (Fin n → Fin (labelCount m)) → L.K) (ts : List (Fin S.types)) (pos : List (Fin n)) :
    Prop :=
  ∃ g ∈ P.actual ts [], ∃ c : L.K, ∀ z, f z = c * evalAt g (pinsOf q z ts pos)

variable {q P}

/-- Pin representations transport along equalities of the sites and positions. -/
theorem Rep.congr {n : ℕ} {f : (Fin n → Fin (labelCount m)) → L.K} {ts ts' : List (Fin S.types)}
    {pos pos' : List (Fin n)} (h : Rep q P f ts pos) (hts : ts = ts') (hpos : pos = pos') :
    Rep q P f ts' pos' := by
  subst hts hpos
  exact h

/-- A function with a pin representation lies in the pin functions. -/
theorem Rep.mem_pinFunctions {n : ℕ} {f : (Fin n → Fin (labelCount m)) → L.K} {ts : List (Fin S.types)}
    {pos : List (Fin n)} (hlen : pos.length = ts.length) (h : Rep q P f ts pos) :
    f ∈ pinFunctions P q n := by
  obtain ⟨g, hg, c, hf⟩ := h
  exact ⟨ts, pos, hlen, g, hg, c, hf⟩

/-- Every pin function has a pin representation. -/
theorem Rep.of_mem_pinFunctions {n : ℕ} {f : (Fin n → Fin (labelCount m)) → L.K}
    (h : f ∈ pinFunctions P q n) : ∃ ts pos, pos.length = ts.length ∧ Rep q P f ts pos := by
  obtain ⟨ts, pos, hlen, g, hg, c, hf⟩ := h
  exact ⟨ts, pos, hlen, g, hg, c, hf⟩

/-- The constant function one is represented by the empty pin word. -/
theorem Rep.one (n : ℕ) : Rep q P (fun _ : Fin n → Fin (labelCount m) => (1 : L.K)) [] [] :=
  ⟨1, P.id_mem [], 1, fun z => by
    unfold evalAt
    change (1 : L.K) = 1 * ((1 : SiteTensor L S [] []) * (1 : SiteTensor L S [] [])) () ()
    simp⟩

/-- Pin representations multiply by concatenating the pin words. -/
theorem Rep.mul {n : ℕ} {f f' : (Fin n → Fin (labelCount m)) → L.K} {ts ts' : List (Fin S.types)}
    {pos pos' : List (Fin n)} (hlen : pos.length = ts.length) (h : Rep q P f ts pos)
    (h' : Rep q P f' ts' pos') : Rep q P (fun z => f z * f' z) (ts ++ ts') (pos ++ pos') := by
  obtain ⟨g, hg, c, hf⟩ := h
  obtain ⟨g', hg', c', hf'⟩ := h'
  refine ⟨siteKron g g', P.tensor_mem _ _ hg hg', c * c', fun z => ?_⟩
  show f z * f' z = _
  rw [hf, hf', pinsOf_append q z ts pos hlen ts' pos', evalAt_kron]
  ring

/-- Pin representations are preserved by reindexing the labels. -/
theorem Rep.reindex {n n' : ℕ} {f : (Fin n → Fin (labelCount m)) → L.K} {ts : List (Fin S.types)}
    {pos : List (Fin n)} (h : Rep q P f ts pos) (index : Fin n → Fin n') :
    Rep q P (fun a => f (a ∘ index)) ts (pos.map index) := by
  obtain ⟨g, hg, c, hf⟩ := h
  exact ⟨g, hg, c, fun a => by show f (a ∘ index) = _; rw [hf, pinsOf_map]⟩

/-- Pin representations are preserved by scalar multiplication. -/
theorem Rep.smul {n : ℕ} {f : (Fin n → Fin (labelCount m)) → L.K} {ts : List (Fin S.types)}
    {pos : List (Fin n)} (h : Rep q P f ts pos) (c : L.K) : Rep q P (fun z => c * f z) ts pos := by
  obtain ⟨g, hg, c', hf⟩ := h
  exact ⟨g, hg, c * c', fun z => by show c * f z = _; rw [hf, mul_assoc]⟩

variable (q P) in
/-- The hypotheses on the pins: resolutions of every type by points of `P` with equal traces. -/
structure PinHyp : Prop where
  res : ∀ t, IsResolution P t (m t) (q t)
  mem : ∀ t d, q t d ∈ P.actual [] [t]
  trc : ∀ t, ∃ τ : L.K, ∀ d, Pins.tr (q t d) = τ

/-- Evaluating a composite moves the operator onto the vector. -/
theorem evalAt_mul {ts ts' : List (Fin S.types)} (g : SiteTensor L S ts' []) (O : SiteTensor L S ts ts')
    (v : SiteTensor L S [] ts) : evalAt (g * O) v = evalAt g (O * v) := by
  unfold evalAt
  rw [Matrix.mul_assoc]

/-- The pin value at a live site is the pin at the point of the label. -/
theorem pinVal_live (t : Fin S.types) (ht : 0 < m t) (l : Fin (labelCount m)) :
    pinVal q t l = q t (pointOf m l t ht) := by
  unfold pinVal
  simp [ht]

/-- The site Kronecker product is homogeneous in its second factor. -/
theorem siteKron_smul_right {X Y X' Y' : List (Fin S.types)} (c : L.K) (A : SiteTensor L S X Y)
    (B : SiteTensor L S X' Y') : siteKron A (c • B) = c • siteKron A B := by
  ext y x
  change A _ _ * (c * B _ _) = c * (A _ _ * B _ _)
  ring

/-- The COPY of a slot followed by the graded move of the copy to the front. -/
theorem copy_move {t : Fin S.types} (U W : List (Fin S.types)) (A : SiteTensor L S [] U)
    (v : SiteTensor L S [] [t]) (B : SiteTensor L S [] W) (δ : SiteTensor L S [t] [t, t]) (κ : L.K)
    (hδ : δ * v = κ • siteKron v v) (hv : ∀ E, v (E, ()) () ≠ 0 → siteParity S E = 0) :
    Moves.mulM (B := WordSiteIdx S (U ++ t :: t :: W)) (moveLeft U t (t :: W) : SiteTensor L S _ _)
        (siteKron (1 : SiteTensor L S U U) (siteKron δ (1 : SiteTensor L S W W)) *
          siteKron A (siteKron v B)) =
      κ • siteKron v (siteKron A (siteKron v B)) := by
  have eK : siteKron (1 : SiteTensor L S U U) (siteKron δ (1 : SiteTensor L S W W)) *
      siteKron A (siteKron v B) = κ • siteKron A (siteKron v (siteKron v B)) := by
    rw [siteKron_mul_siteKron, siteKron_mul_siteKron, hδ, Pins.t_one_mul, Pins.t_one_mul,
      Pins.siteKron_smul_left, Pins.kron_assoc_single, siteKron_smul_right]
  rw [eK]
  unfold Moves.mulM
  rw [Matrix.mul_smul]
  congr 1
  exact moveLeft_even U t (t :: W) A v (siteKron v B) hv

/-- **Feeding a slot by the COPY of a later slot of the same type and variable.** -/
theorem Rep.elim {n : ℕ} {f : (Fin n → Fin (labelCount m)) → L.K} (hq : PinHyp q P)
    {t : Fin S.types} (ht : 0 < m t) {i : Fin n} {U W : List (Fin S.types)} {PU PW : List (Fin n)}
    (hU : PU.length = U.length)
    (h : Rep q P f (t :: (U ++ t :: W)) (i :: (PU ++ i :: PW))) :
    Rep q P f (U ++ t :: W) (PU ++ i :: PW) := by
  obtain ⟨g, hg, c, hf⟩ := h
  obtain ⟨cδ, hcδ, hδ⟩ := (hq.res t).spider
  obtain ⟨τ, hτ⟩ := hq.trc t
  have hτ0 : τ ≠ 0 := by
    have := Pins.tr_ne_zero (hq.res t) ⟨0, ht⟩
    rwa [hτ] at this
  let δ : SiteTensor L S [t] [t, t] := cδ • Pins.copyTensor conj (q t)
  let K1 := siteKron (1 : SiteTensor L S U U) (siteKron δ (1 : SiteTensor L S W W))
  have hK1 : K1 ∈ P.actual (U ++ ([t] ++ W)) (U ++ ([t, t] ++ W)) :=
    P.tensor_mem _ _ (P.id_mem U) (P.tensor_mem _ _ hδ (P.id_mem W))
  let O : SiteTensor L S (U ++ t :: W) (t :: (U ++ t :: W)) :=
    Moves.mulM (B := WordSiteIdx S (U ++ t :: t :: W)) (moveLeft U t (t :: W) : SiteTensor L S _ _) K1
  have hO : O ∈ P.actual _ _ := P.comp_mem _ _ hK1 (P.moveLeft_mem U t (t :: W))
  let g' : SiteTensor L S (U ++ t :: W) [] := Moves.mulM (B := WordSiteIdx S (t :: (U ++ t :: W))) g O
  have hg' : g' ∈ P.actual _ _ := P.comp_mem _ _ hO hg
  refine ⟨g', hg', c * (cδ * τ)⁻¹, fun z => ?_⟩
  have hvq : pinVal q t (z i) = q t (pointOf m (z i) t ht) := pinVal_live (q := q) t ht (z i)
  have heven : ∀ E, pinVal q t (z i) (E, ()) () ≠ 0 → siteParity S E = 0 := by
    rw [hvq]; exact Pins.entry_even (hq.res t) _
  have hδv : δ * pinVal q t (z i) = (cδ * τ) • siteKron (pinVal q t (z i)) (pinVal q t (z i)) := by
    rw [hvq]
    change (cδ • Pins.copyTensor conj (q t)) * q t _ = _
    rw [Pins.t_smul_mul, Pins.copyTensor_mul (hq.res t), hτ, smul_smul]
  have hpins : pinsOf q z (U ++ t :: W) (PU ++ i :: PW) =
      siteKron (pinsOf q z U PU) (siteKron (pinVal q t (z i)) (pinsOf q z W PW)) :=
    pinsOf_append q z U PU hU (t :: W) (i :: PW)
  have hmove := copy_move U W (pinsOf q z U PU) (pinVal q t (z i)) (pinsOf q z W PW) δ (cδ * τ) hδv heven
  have key : evalAt g' (pinsOf q z (U ++ t :: W) (PU ++ i :: PW)) =
      (cδ * τ) * evalAt g (pinsOf q z (t :: (U ++ t :: W)) (i :: (PU ++ i :: PW))) := by
    rw [hpins]
    unfold evalAt
    unfold Moves.mulM at hmove
    simp only [g', O, K1, Moves.mulM, Matrix.mul_assoc]
    rw [hmove, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      show pinsOf q z (t :: (U ++ t :: W)) (i :: (PU ++ i :: PW)) =
        siteKron (pinVal q t (z i)) (pinsOf q z (U ++ t :: W) (PU ++ i :: PW)) from rfl, hpins]
  rw [hf, key]
  field_simp

/-- Pin representations transfer to pointwise equal functions. -/
theorem Rep.of_eq {n : ℕ} {f f' : (Fin n → Fin (labelCount m)) → L.K} {ts : List (Fin S.types)}
    {pos : List (Fin n)} (h : Rep q P f' ts pos) (e : ∀ z, f z = f' z) : Rep q P f ts pos := by
  obtain ⟨g, hg, c, hf⟩ := h
  exact ⟨g, hg, c, fun z => (e z).trans (hf z)⟩

/-- The tensor product of the traces of a word. -/
def traceWord : (ts : List (Fin S.types)) → SiteTensor L S ts []
  | [] => (1 : SiteTensor L S [] [])
  | t :: ts => siteKron (siteTrace t : SiteTensor L S [t] []) (traceWord ts)

/-- The trace word is actual. -/
theorem traceWord_mem : ∀ ts : List (Fin S.types), (traceWord ts : SiteTensor L S ts []) ∈ P.actual ts []
  | [] => P.id_mem []
  | t :: ts => P.tensor_mem _ _ (P.trace_mem t) (traceWord_mem ts)

/-- The common trace of the points of a type. -/
def tauOf (hq : PinHyp q P) (t : Fin S.types) : L.K := Classical.choose (hq.trc t)

/-- The trace of each pin point at a site is the common value `τ`. -/
theorem tr_eq_tauOf (hq : PinHyp q P) (t : Fin S.types) (d : Fin (m t)) : Pins.tr (q t d) = tauOf hq t :=
  Classical.choose_spec (hq.trc t) d

/-- The common trace `τ` at a live site is nonzero. -/
theorem tauOf_ne_zero (hq : PinHyp q P) {t : Fin S.types} (ht : 0 < m t) : tauOf hq t ≠ 0 := by
  rw [← tr_eq_tauOf hq t ⟨0, ht⟩]
  exact Pins.tr_ne_zero (hq.res t) _

/-- Evaluating the trace word on a pin tensor gives the product of the traces. -/
theorem evalAt_traceWord (hq : PinHyp q P) {n : ℕ} (z : Fin n → Fin (labelCount m)) :
    ∀ (ts : List (Fin S.types)) (pos : List (Fin n)), pos.length = ts.length → (∀ t ∈ ts, 0 < m t) →
      evalAt (traceWord ts) (pinsOf q z ts pos) = (ts.map (tauOf hq)).prod
  | [], [], _, _ => by
    unfold evalAt
    change ((1 : SiteTensor L S [] []) * (1 : SiteTensor L S [] [])) () () = 1
    simp
  | [], _ :: _, h, _ => absurd h (by simp)
  | _ :: _, [], h, _ => absurd h (by simp)
  | t :: ts, i :: pos, h, hl => by
    have ht : 0 < m t := hl t (List.mem_cons_self ..)
    have ih := evalAt_traceWord hq z ts pos (by simpa using h) (fun t' h' => hl t' (List.mem_cons_of_mem _ h'))
    change evalAt (siteKron (siteTrace t : SiteTensor L S [t] []) (traceWord ts))
      (siteKron (pinVal q t (z i)) (pinsOf q z ts pos)) = _
    rw [evalAt_kron, ih, List.map_cons, List.prod_cons, pinVal_live (q := q) t ht]
    congr 1
    unfold evalAt
    have e := congrFun (congrFun (Pins.trace_mul (r := q t) (pointOf m (z i) t ht)) ()) ()
    rw [tr_eq_tauOf hq] at e
    simp at e
    exact e

/-- **Counits append a word of resolved slots.** -/
theorem Rep.appendLive (hq : PinHyp q P) {n : ℕ} {f : (Fin n → Fin (labelCount m)) → L.K}
    {ts : List (Fin S.types)} {pos : List (Fin n)} (hlen : pos.length = ts.length) (h : Rep q P f ts pos)
    (ts2 : List (Fin S.types)) (pos2 : List (Fin n)) (hlen2 : pos2.length = ts2.length)
    (hlive : ∀ t ∈ ts2, 0 < m t) : Rep q P f (ts ++ ts2) (pos ++ pos2) := by
  have hk : (ts2.map (tauOf hq)).prod ≠ 0 := by
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨t, ht, e⟩ := List.mem_map.mp h0
    exact tauOf_ne_zero hq (hlive t ht) e
  have h2 : Rep q P (fun _ => (ts2.map (tauOf hq)).prod) ts2 pos2 :=
    ⟨traceWord ts2, traceWord_mem ts2, 1, fun z => by
      rw [one_mul, evalAt_traceWord hq z ts2 pos2 hlen2 hlive]⟩
  refine ((Rep.mul hlen h h2).smul ((ts2.map (tauOf hq)).prod)⁻¹).of_eq fun z => ?_
  field_simp

variable (m) in
/-- The resolved types, in order. -/
def liveTypes : List (Fin S.types) := (List.finRange S.types).filter fun t => 0 < m t

variable (m) in
/-- The canonical slots of arity `n`: one per variable and resolved type. -/
def canonSlots (n : ℕ) : List (Fin S.types × Fin n) :=
  (List.finRange n).flatMap fun i => (liveTypes m).map fun t => (t, i)

/-- Every live type and position appears in the canonical slots. -/
theorem mem_canonSlots {n : ℕ} {t : Fin S.types} (ht : 0 < m t) (i : Fin n) : (t, i) ∈ canonSlots m n := by
  simp [canonSlots, liveTypes, ht]

/-- The types in the canonical slots are live. -/
theorem live_of_mem_canon {n : ℕ} {t : Fin S.types} (h : t ∈ (canonSlots m n).map Prod.fst) : 0 < m t := by
  rw [List.mem_map] at h
  obtain ⟨⟨t', i⟩, hm, rfl⟩ := h
  rw [canonSlots, List.mem_flatMap] at hm
  obtain ⟨j, _, hm⟩ := hm
  rw [List.mem_map] at hm
  obtain ⟨t'', ht'', e⟩ := hm
  simp only [Prod.mk.injEq] at e
  rw [← e.1]
  simpa [liveTypes] using ht''

/-- Feeding every slot of a word of resolved slots from the canonical slots. -/
theorem Rep.elim_all (hq : PinHyp q P) {n : ℕ} {f : (Fin n → Fin (labelCount m)) → L.K} :
    ∀ (ts : List (Fin S.types)) (pos : List (Fin n)), pos.length = ts.length → (∀ t ∈ ts, 0 < m t) →
      Rep q P f (ts ++ (canonSlots m n).map Prod.fst) (pos ++ (canonSlots m n).map Prod.snd) →
      Rep q P f ((canonSlots m n).map Prod.fst) ((canonSlots m n).map Prod.snd)
  | [], [], _, _, h => h
  | [], _ :: _, hl, _, _ => absurd hl (by simp)
  | _ :: _, [], hl, _, _ => absurd hl (by simp)
  | t :: ts, i :: pos, hl, hlive, h => by
    have ht : 0 < m t := hlive t (List.mem_cons_self ..)
    obtain ⟨A, B, hAB⟩ := List.append_of_mem (mem_canonSlots ht i)
    have hlen : pos.length = ts.length := by simpa using hl
    have h1 : Rep q P f (t :: ((ts ++ A.map Prod.fst) ++ t :: B.map Prod.fst))
        (i :: ((pos ++ A.map Prod.snd) ++ i :: B.map Prod.snd)) :=
      h.congr (by rw [hAB]; simp) (by rw [hAB]; simp)
    have h2 := Rep.elim hq ht (by simp [hlen]) h1
    have h3 : Rep q P f (ts ++ (canonSlots m n).map Prod.fst) (pos ++ (canonSlots m n).map Prod.snd) :=
      h2.congr (by rw [hAB]; simp) (by rw [hAB]; simp)
    exact Rep.elim_all hq ts pos hlen (fun t' h' => hlive t' (List.mem_cons_of_mem _ h')) h3

/-- A word containing a type of spin zero has no indices. -/
theorem isEmpty_wordSiteIdx {t : Fin S.types} (ht : S.spin t = 0) :
    ∀ ts : List (Fin S.types), t ∈ ts → IsEmpty (WordSiteIdx S ts)
  | [], h => absurd h List.not_mem_nil
  | t' :: ts, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨fun x => Fin.elim0 (Fin.cast ht x.1.1)⟩
    · have := isEmpty_wordSiteIdx ht ts h
      exact ⟨fun x => this.false x.2⟩

/-- **The canonical form**: every representation has one on the canonical word. -/
theorem Rep.canonical (hq : PinHyp q P) {n : ℕ} {f : (Fin n → Fin (labelCount m)) → L.K}
    {ts : List (Fin S.types)} {pos : List (Fin n)} (hlen : pos.length = ts.length) (h : Rep q P f ts pos) :
    Rep q P f ((canonSlots m n).map Prod.fst) ((canonSlots m n).map Prod.snd) := by
  by_cases hlive : ∀ t ∈ ts, 0 < m t
  · exact Rep.elim_all hq ts pos hlen hlive
      (Rep.appendLive hq hlen h _ _ (by simp) fun t ht => live_of_mem_canon ht)
  · obtain ⟨t, ht, hm⟩ := not_forall₂.mp hlive
    have hspin : S.spin t = 0 := spin_zero_of_resolution (hq.res t) (Nat.eq_zero_of_not_pos hm)
    have := isEmpty_wordSiteIdx hspin ts ht
    obtain ⟨g, hg, c, hf⟩ := h
    refine ⟨traceWord _, traceWord_mem _, 0, fun z => ?_⟩
    rw [hf, zero_mul]
    unfold evalAt
    change c * ∑ x : WordSiteIdx S ts, g () x * pinsOf q z ts pos x () = 0
    rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]

section ProductCode

/-- The Kronecker product is bilinear in sums. -/
theorem siteKron_sum_sum {X Y X' Y' : List (Fin S.types)} {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : ι → SiteTensor L S X Y) (b : κ → SiteTensor L S X' Y') :
    siteKron (∑ i, a i) (∑ k, b k) = ∑ i, ∑ k, siteKron (a i) (b k) := by
  ext y x
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Finset.sum_mul_sum]

/-- The points of the types of a list chosen by one point per resolved type. -/
def kronOver (q : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t])
    (g : (i : Live m) → Fin (m i.1)) : (ts : List (Fin S.types)) → (∀ t ∈ ts, 0 < m t) → SiteTensor L S [] ts
  | [], _ => (1 : SiteTensor L S [] [])
  | t :: ts, h => siteKron (q t (g ⟨t, h t (List.mem_cons_self ..)⟩))
      (kronOver q g ts fun t' h' => h t' (List.mem_cons_of_mem _ h'))

/-- The units of the types of a list. -/
def unitsOver : (ts : List (Fin S.types)) → SiteTensor L S [] ts
  | [] => (1 : SiteTensor L S [] [])
  | t :: ts => siteKron (siteUnit t : SiteTensor L S [] [t]) (unitsOver ts)

/-- The unit tensor over a word is actual. -/
theorem unitsOver_mem : ∀ ts : List (Fin S.types), (unitsOver ts : SiteTensor L S [] ts) ∈ P.actual [] ts
  | [] => P.id_mem []
  | t :: ts => P.tensor_mem _ _ (P.unit_mem t) (unitsOver_mem ts)

end ProductCode

/-- The Kronecker product over a word depends only on the labels of its types. -/
theorem kronOver_congr {g g' : (i : Live m) → Fin (m i.1)} :
    ∀ (ts : List (Fin S.types)) (h : ∀ t ∈ ts, 0 < m t), (∀ i : Live m, i.1 ∈ ts → g i = g' i) →
      kronOver q g ts h = kronOver q g' ts h
  | [], _, _ => rfl
  | t :: ts, h, hg => by
    unfold kronOver
    rw [hg ⟨t, _⟩ (List.mem_cons_self ..),
      kronOver_congr ts _ fun i hi => hg i (List.mem_cons_of_mem _ hi)]

/-- Summing the Kronecker products of resolution points over all labels gives a multiple of the
    unit tensor. -/
theorem sum_kronOver (hres : ∀ t, IsResolution P t (m t) (q t)) :
    ∀ (ts : List (Fin S.types)) (h : ∀ t ∈ ts, 0 < m t), ts.Nodup →
      ∑ g : (i : Live m) → Fin (m i.1), kronOver q g ts h =
        (∏ i ∈ Finset.univ.filter (fun i : Live m => i.1 ∉ ts), (m i.1 : L.K)) • unitsOver ts
  | [], _, _ => by
    classical
    simp only [kronOver, unitsOver, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_fin, List.not_mem_nil, not_false_eq_true, Finset.filter_true]
    rw [← Nat.cast_smul_eq_nsmul L.K]
    push_cast
    rfl
  | t :: ts, h, hnd => by
    classical
    have : CharZero L.K := algebraRat.charZero L.K
    have htl : 0 < m t := h t (List.mem_cons_self ..)
    have htn : t ∉ ts := (List.nodup_cons.mp hnd).1
    have h' : ∀ t' ∈ ts, 0 < m t' := fun t' h'' => h t' (List.mem_cons_of_mem _ h'')
    have ih := sum_kronOver hres ts h' (List.nodup_cons.mp hnd).2
    let i0 : Live m := ⟨t, htl⟩
    let β : Live m → Type := fun i => Fin (m i.1)
    let e := Equiv.piSplitAt i0 β
    let X : ((j : {j : Live m // j ≠ i0}) → β j.1) → SiteTensor L S [] ts :=
      fun g' => kronOver q (e.symm (⟨0, htl⟩, g')) ts h'
    have hX : ∀ (d : Fin (m t)) g', kronOver q (e.symm (d, g')) ts h' = X g' := by
      intro d g'
      apply kronOver_congr
      intro i hi
      have hne : i ≠ i0 := fun e' => htn (by
        rw [show t = i.1 from (congrArg Subtype.val e').symm]; exact hi)
      simp [e, Equiv.piSplitAt, hne]
    have hsplit : ∀ F : ((i : Live m) → β i) → SiteTensor L S [] (t :: ts),
        ∑ g, F g = ∑ d : Fin (m t), ∑ g', F (e.symm (d, g')) := by
      intro F
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hsplit' : ∀ F : ((i : Live m) → β i) → SiteTensor L S [] ts,
        ∑ g, F g = ∑ d : Fin (m t), ∑ g', F (e.symm (d, g')) := by
      intro F
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hsumX : ∑ g', X g' = ((m t : L.K))⁻¹ •
        ((∏ i ∈ Finset.univ.filter (fun i : Live m => i.1 ∉ ts), (m i.1 : L.K)) • unitsOver ts) := by
      rw [← ih, hsplit']
      simp_rw [hX]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul L.K, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr htl.ne'), one_smul]
    rw [hsplit]
    have hF : ∀ (d : Fin (m t)) g', kronOver q (e.symm (d, g')) (t :: ts) h =
        siteKron (q t d) (X g') := by
      intro d g'
      unfold kronOver
      rw [hX]
      congr 2
      simp [e, Equiv.piSplitAt, i0]
    simp_rw [hF]
    rw [← siteKron_sum_sum, (hres t).sum, hsumX, smul_smul, siteKron_smul_right]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    have hset : Finset.univ.filter (fun i : Live m => i.1 ∉ ts) =
        insert i0 (Finset.univ.filter (fun i : Live m => i.1 ∉ t :: ts)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, List.mem_cons, not_or]
      constructor
      · intro hi
        by_cases h0 : i = i0
        · exact Or.inl h0
        · exact Or.inr ⟨fun e' => h0 (Subtype.ext e'), hi⟩
      · rintro (rfl | ⟨_, hi⟩)
        · exact htn
        · exact hi
    rw [hset, Finset.prod_insert (by simp [i0])]
    have hmt : (m t : L.K) ≠ 0 := Nat.cast_ne_zero.mpr htl.ne'
    change (m t : L.K)⁻¹ * ((m t : L.K) * _) = _
    rw [← mul_assoc, inv_mul_cancel₀ hmt, one_mul]

/-- Every type in the list of live types is live. -/
theorem liveTypes_live : ∀ t ∈ liveTypes m, 0 < m t := by
  intro t ht
  simpa [liveTypes] using ht

/-- The list of live types is duplicate-free. -/
theorem liveTypes_nodup : (liveTypes m).Nodup :=
  (List.nodup_finRange _).filter _

/-- The pin tensor at a constant position is the Kronecker product of the labelled points. -/
theorem pinsOf_const {n : ℕ} (z : Fin n → Fin (labelCount m)) (j : Fin n) :
    ∀ (ts : List (Fin S.types)) (h : ∀ t ∈ ts, 0 < m t),
      pinsOf q z ts (ts.map fun _ => j) = kronOver q (label m (z j)) ts h
  | [], _ => rfl
  | t :: ts, h => by
    change siteKron (pinVal q t (z j)) (pinsOf q z ts (ts.map fun _ => j)) = _
    rw [pinsOf_const z j ts, pinVal_live (q := q) t (h t (List.mem_cons_self ..))]
    rfl

/-- The types of the canonical slots for `n + 1` positions append the live types. -/
theorem canonFst_succ (n : ℕ) :
    (canonSlots m (n + 1)).map Prod.fst = (canonSlots m n).map Prod.fst ++ liveTypes m := by
  simp [canonSlots, List.finRange_succ_last, List.map_flatMap, List.flatMap_map, Function.comp_def]

/-- The positions of the canonical slots for `n + 1` positions append the last position. -/
theorem canonSnd_succ (n : ℕ) :
    (canonSlots m (n + 1)).map Prod.snd =
      ((canonSlots m n).map Prod.snd).map Fin.castSucc ++ (liveTypes m).map fun _ => Fin.last n := by
  simp [canonSlots, List.finRange_succ_last, List.map_flatMap, List.flatMap_map, Function.comp_def]

/-- Evaluation is additive in the vector. -/
theorem evalAt_sum {ts : List (Fin S.types)} {ι : Type} [Fintype ι] (g : SiteTensor L S ts [])
    (v : ι → SiteTensor L S [] ts) : evalAt g (∑ i, v i) = ∑ i, evalAt g (v i) := by
  unfold evalAt
  change ∑ x, g () x * (∑ i, v i) x () = ∑ i, ∑ x, g () x * v i x ()
  simp only [Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- The site Kronecker product distributes over finite sums in its second factor. -/
theorem siteKron_sum_right {X Y X' Y' : List (Fin S.types)} {ι : Type} [Fintype ι]
    (A : SiteTensor L S X Y) (b : ι → SiteTensor L S X' Y') :
    siteKron A (∑ i, b i) = ∑ i, siteKron A (b i) := by
  have h := siteKron_sum_sum (fun _ : Unit => A) b
  simpa using h

/-- Evaluation commutes with scalar multiplication of the vector. -/
theorem evalAt_smul {ts : List (Fin S.types)} (g : SiteTensor L S ts []) (c : L.K) (v : SiteTensor L S [] ts) :
    evalAt g (c • v) = c * evalAt g v := by
  unfold evalAt
  rw [Pins.t_mul_smul]
  rfl

/-- **Summing the last variable** of a pin-evaluation function. -/
theorem pinFunctions_sumLast (hq : PinHyp q P) {n : ℕ} {f : (Fin (n + 1) → Fin (labelCount m)) → L.K}
    (hf : f ∈ pinFunctions P q (n + 1)) :
    (fun a => ∑ c, f (Fin.snoc a c)) ∈ pinFunctions P q n := by
  obtain ⟨ts, pos, hlen, hrep⟩ := Rep.of_mem_pinFunctions hf
  have hc := (Rep.canonical hq hlen hrep).congr (canonFst_succ n) (canonSnd_succ n)
  obtain ⟨g, hg, c, hfg⟩ := hc
  have hlenC : ((canonSlots m n).map Prod.snd).length = ((canonSlots m n).map Prod.fst).length := by simp
  have hsplit : ∀ (a : Fin n → Fin (labelCount m)) (c' : Fin (labelCount m)),
      pinsOf q (Fin.snoc a c') ((canonSlots m n).map Prod.fst ++ liveTypes m)
        (((canonSlots m n).map Prod.snd).map Fin.castSucc ++ (liveTypes m).map fun _ => Fin.last n) =
      siteKron (pinsOf q a ((canonSlots m n).map Prod.fst) ((canonSlots m n).map Prod.snd))
        (kronOver q (label m c') (liveTypes m) liveTypes_live) := by
    intro a c'
    rw [pinsOf_append q _ _ _ (by simp), pinsOf_map,
      pinsOf_const (q := q) (Fin.snoc a c' : Fin (n + 1) → Fin (labelCount m)) (Fin.last n) _ liveTypes_live]
    have e1 : (Fin.snoc a c' : Fin (n + 1) → Fin (labelCount m)) ∘ Fin.castSucc = a := by
      funext i; simp
    rw [e1]
    simp
  let κ : L.K := ∏ i ∈ Finset.univ.filter (fun i : Live m => i.1 ∉ liveTypes m), (m i.1 : L.K)
  have hsum : ∑ c' : Fin (labelCount m), kronOver q (label m c') (liveTypes m) liveTypes_live =
      κ • unitsOver (liveTypes m) := by
    rw [(label m).sum_comp (fun g' => kronOver q g' (liveTypes m) liveTypes_live)]
    exact sum_kronOver hq.res _ _ liveTypes_nodup
  let K1 := siteKron (1 : SiteTensor L S ((canonSlots m n).map Prod.fst) ((canonSlots m n).map Prod.fst))
    (unitsOver (liveTypes m) : SiteTensor L S [] (liveTypes m))
  have hK1 : K1 ∈ P.actual _ _ := P.tensor_mem _ _ (P.id_mem _) (unitsOver_mem (liveTypes m))
  have hrep'' : Rep q P (fun a => ∑ c', f (Fin.snoc a c')) ((canonSlots m n).map Prod.fst ++ [])
      ((canonSlots m n).map Prod.snd ++ []) := by
    refine ⟨g * K1, P.comp_mem _ _ hK1 hg, c * κ, fun a => ?_⟩
    simp only [hfg, hsplit]
    rw [← Finset.mul_sum, ← evalAt_sum, ← siteKron_sum_right, hsum, siteKron_smul_right, evalAt_smul,
      evalAt_mul, pinsOf_append q a _ _ hlenC [] [], siteKron_mul_siteKron, Pins.t_one_mul]
    rw [show (unitsOver (liveTypes m) : SiteTensor L S [] (liveTypes m)) * pinsOf q a [] [] =
      unitsOver (liveTypes m) from Pins.t_mul_one _]
    ring
  exact (hrep''.congr (List.append_nil _) (List.append_nil _)).mem_pinFunctions hlenC

/-- **The record family of a resolution step** (Lemma 12.1 on the product code). -/
def recordFamily (hq : PinHyp q P) :
    SymPlGH.Problem.CaiChen.ClosedRecordFamily (L.toMatrixValuePresentation (labelCount m)) where
  functions n := pinFunctions P q n
  one n := (Rep.one n).mem_pinFunctions rfl
  mul {n f g} hf hg := by
    obtain ⟨ts, pos, hlen, r1⟩ := Rep.of_mem_pinFunctions hf
    obtain ⟨ts', pos', hlen', r2⟩ := Rep.of_mem_pinFunctions hg
    exact (Rep.mul hlen r1 r2).mem_pinFunctions (by simp [hlen, hlen'])
  reindex {n n' f} hf index := by
    obtain ⟨ts, pos, hlen, r1⟩ := Rep.of_mem_pinFunctions hf
    exact (r1.reindex index).mem_pinFunctions (by simpa using hlen)
  sumLast {n f} hf := pinFunctions_sumLast hq hf

/-- Evaluation on the canonical pins, as a linear map. -/
def canonEval (n : ℕ) :
    SiteTensor L S ((canonSlots m n).map Prod.fst) [] →ₗ[L.K] ((Fin n → Fin (labelCount m)) → L.K) where
  toFun g z := evalAt g (pinsOf q z ((canonSlots m n).map Prod.fst) ((canonSlots m n).map Prod.snd))
  map_add' a b := by
    funext z
    simp only [evalAt, Matrix.add_mul, Matrix.add_apply, Pi.add_apply]
  map_smul' c a := by
    funext z
    simp only [evalAt, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]

/-- **Finitely many rays** at every arity. -/
theorem recordFamily_finite (hq : PinHyp q P) (n : ℕ) :
    (SymPlGH.projectiveRay L.K '' pinFunctions P q n).Finite := by
  have hfin := P.finite ((canonSlots m n).map Prod.fst) []
  refine ((hfin.image (Submodule.map (canonEval (q := q) n))).insert ⊥).subset ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨ts, pos, hlen, hrep⟩ := Rep.of_mem_pinFunctions hf
  obtain ⟨g, hg, c, hfg⟩ := Rep.canonical hq hlen hrep
  have hfe : f = c • canonEval (q := q) n g := funext fun z => hfg z
  by_cases hc : c = 0
  · left
    rw [hfe, hc, zero_smul, SymPlGH.projectiveRay_zero]
  · right
    refine ⟨SymPlGH.projectiveRay L.K g, ⟨g, hg, rfl⟩, ?_⟩
    rw [hfe, SymPlGH.projectiveRay_smul_nonzero L.K c hc]
    simp only [SymPlGH.projectiveRay, Submodule.map_span, Set.image_singleton]

/-- **Records are members up to a scalar** once their products with one conjugated entry are pin
evaluations (the text's `f(z) conj f(z₀) = Tr(b b^* r_z a a^* r_{z₀})`). -/
theorem member_of_mul_conj (hq : PinHyp q P) {n : ℕ} (F : (Fin n → Fin (labelCount m)) → L.K)
    (σ : L.K →+* L.K) (h : ∀ z₀, (fun z => F z * σ (F z₀)) ∈ pinFunctions P q n) :
    F = 0 ∨ F ∈ (recordFamily hq).scaled.functions n := by
  by_cases hF : F = 0
  · exact Or.inl hF
  · right
    obtain ⟨z₀, hz₀⟩ : ∃ z₀, F z₀ ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact hF (funext hall)
    have hc : σ (F z₀) ≠ 0 := (map_ne_zero σ).mpr hz₀
    refine ⟨(σ (F z₀))⁻¹, inv_ne_zero hc, fun z => F z * σ (F z₀), h z₀, ?_⟩
    funext z
    change F z = (σ (F z₀))⁻¹ * (F z * σ (F z₀))
    field_simp

end Resolved

end SymPlGH.Evaluation.Odd.Overlap
