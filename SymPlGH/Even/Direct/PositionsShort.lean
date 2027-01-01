module

public import SymPlGH.Even.Direct.StripPositions

/-!
# Short forms of the members along the elimination

Lemma 14.34. A member of the instrumented
elimination is kept in the short form `U · ε`: `U` free of frames and `ε` the unit or one
frame, equal to the member at every assignment of the variables and the frames (`Short`). The size of `U` is counted
against a band: with the height `h j` of the frame `j` (one more than the potential of its rank), the short form at
the band `top` within `M` asks `|U| + c · h(ε) ≤ c · top + M`. A rotation multiplies by the inverse of the top label,
whose short form has at most two nodes per occurrence (`rootRep`, `size_rootRep_le`). A cap substitutes the frame `j`
of an entering run by `P⁻¹ · b`, `b` the member of the leaving run paired with it; when the band of `b` lies below the
height of `j` and `c ≥ 2M + 3`, the substituted member keeps its band within `M` (`Short.subst`, `Short.capSubst`): the
substitution chain descends through the heights, each step paid by one band.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The top label with its units deleted -/

section Root

variable {n : ℕ} {S : CouponSignature n}

/-- **The number of occurrences of an expression**: the leaves of its top label. -/
def occCount : CExpr S → ℕ
  | .occ _ => 1
  | .comp f g => occCount f + occCount g
  | .tensor f g => occCount f + occCount g
  | _ => 0

end Root

/-! ## Short forms -/

section Short

variable (h : ℕ → ℕ)

/-- **A short form of a term at the band `top` within `M`** (Lemma 14.34): a term `U` free of
frames and at most one frame `ε`, equal to the term at every assignment in every group, with
`|U| + c · h(ε) ≤ c · top + M`. -/
def Short (c M top : ℕ) (m : AccTerm) : Prop :=
  ∃ (U : AccTerm) (ε : Option ℕ), AccTerm.frames U = [] ∧
    (∀ {G : Type} [Group G] (leaf fr : ℕ → G), m.eval leaf fr = U.eval leaf fr * ε.elim 1 fr) ∧
    U.size + c * ε.elim 0 h ≤ c * top + M

variable {h}

/-- Short forms hold for every larger bound. -/
theorem Short.mono {c M M' top top' : ℕ} {m : AccTerm} (hm : Short h c M top m) (hM : M ≤ M') (ht : top ≤ top') :
    Short h c M' top' m := by
  obtain ⟨U, ε, hU, he, hs⟩ := hm
  refine ⟨U, ε, hU, he, ?_⟩
  have := Nat.mul_le_mul_left c ht
  omega

/-- **Left multiplication by a term with a short form free of frames** adds its size and one node. -/
theorem Short.mul {c M top d : ℕ} {m Q Q' : AccTerm} (hm : Short h c M top m) (hQ' : AccTerm.frames Q' = [])
    (hQe : ∀ {G : Type} [Group G] (leaf fr : ℕ → G), Q.eval leaf fr = Q'.eval leaf fr) (hQs : Q'.size ≤ d) :
    Short h c (M + d + 1) top (.mul Q m) := by
  obtain ⟨U, ε, hU, he, hs⟩ := hm
  refine ⟨.mul Q' U, ε, by simp [AccTerm.frames, hQ', hU], fun leaf fr => ?_, ?_⟩
  · simp only [AccTerm.eval, he leaf fr, hQe leaf fr, mul_assoc]
  · simp only [AccTerm.size]; omega

/-- Shifting a term keeps its frames. -/
alias frames_shift' := SymPlGH.Record.Direct.frames_shift

/-- Shifting a term keeps its size. -/
theorem size_shift (v : ℕ) : ∀ a : AccTerm, (AccTerm.shift v a).size = a.size
  | .var _ => rfl
  | .frame _ => rfl
  | .one => rfl
  | .mul a b => by simp [AccTerm.shift, AccTerm.size, size_shift v a, size_shift v b]
  | .inv a => by simp [AccTerm.shift, AccTerm.size, size_shift v a]

/-- **A shift of the variables keeps a short form.** -/
theorem Short.shift {c M top : ℕ} {m : AccTerm} (hm : Short h c M top m) (v : ℕ) :
    Short h c M top (AccTerm.shift v m) := by
  obtain ⟨U, ε, hU, he, hs⟩ := hm
  refine ⟨AccTerm.shift v U, ε, by rw [frames_shift', hU], fun leaf fr => ?_, by rw [size_shift]; exact hs⟩
  rw [AccTerm.eval_shift, AccTerm.eval_shift, he]

/-- A frame-free term does not depend on the frames. -/
theorem eval_frameFree {G : Type} [Group G] {U : AccTerm} (hU : AccTerm.frames U = []) (leaf fr fr' : ℕ → G) :
    U.eval leaf fr = U.eval leaf fr' :=
  AccTerm.eval_congr_frames leaf U fun k hk => by rw [hU] at hk; exact absurd hk List.not_mem_nil

/-- **The substitution of the frame of an entering run by the member of the leaving run paired with it**
(Lemma 14.34): when the term before the frame has a short form within `M` free of frames, the
leaving member is short at a band below the height of the frame, and `c ≥ 2M + 3`, every short term keeps its band. -/
theorem Short.subst {c M top topb : ℕ} {m P b : AccTerm} {j : ℕ} (hm : Short h c M top m)
    {UP : AccTerm} (hUP : AccTerm.frames UP = [])
    (hPe : ∀ {G : Type} [Group G] (leaf fr : ℕ → G), P.eval leaf fr = UP.eval leaf fr)
    (hPs : UP.size ≤ M) (hb : Short h c M topb b) (hj : topb + 1 ≤ h j) (hc : 2 * M + 3 ≤ c) :
    Short h c M top (AccTerm.subst j (.mul (.inv P) b) m) := by
  obtain ⟨U, ε, hU, he, hs⟩ := hm
  rcases ε with _ | k
  · refine ⟨U, none, hU, fun leaf fr => ?_, hs⟩
    rw [AccTerm.eval_subst, he]
    simp only [Option.elim]
    rw [eval_frameFree hU leaf _ fr]
  · by_cases hkj : k = j
    · subst hkj
      obtain ⟨Ub, εb, hUb, heb, hsb⟩ := hb
      refine ⟨.mul (.mul U (.inv UP)) Ub, εb, by simp [AccTerm.frames, hU, hUP, hUb], fun leaf fr => ?_, ?_⟩
      · rw [AccTerm.eval_subst, he]
        simp only [Option.elim, Function.update_self, AccTerm.eval, heb leaf fr, hPe leaf fr]
        rw [eval_frameFree hU leaf _ fr]
        group
      · simp only [AccTerm.size, Option.elim] at hs hsb ⊢
        have h1 := Nat.mul_le_mul_left c hj
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
    · refine ⟨U, some k, hU, fun leaf fr => ?_, hs⟩
      rw [AccTerm.eval_subst, he]
      simp only [Option.elim, Function.update_of_ne hkj]
      rw [eval_frameFree hU leaf _ fr]

/-- **A short form of the term before the frame of an entering run**: free of frames, equal at every assignment in
every group, of size at most `M`. -/
def PrefixShort (M : ℕ) (P : AccTerm) : Prop :=
  ∃ UP : AccTerm, AccTerm.frames UP = [] ∧
    (∀ {G : Type} [Group G] (leaf fr : ℕ → G), P.eval leaf fr = UP.eval leaf fr) ∧ UP.size ≤ M

/-- **The pairs of a cap are good for the short forms**: the entering run of every pair is `P · frame j` with `P` free
of frames and short within `M`, and the leaving member is short at a band below the height of `j`. -/
def GoodPairs (h : ℕ → ℕ) (c M : ℕ) (ps : List (AccTerm × AccTerm)) : Prop :=
  ∀ q ∈ ps, ∃ P j, frameOf q.1 = some (P, j) ∧ AccTerm.frames P = [] ∧ PrefixShort M P ∧
    ∃ topb, topb + 1 ≤ h j ∧ Short h c M topb q.2

/-- **The substitutions of a cap keep every short form** (Lemma 14.34): when the pairs are good
and their entering frames are distinct, and `c ≥ 2M + 3`. -/
theorem Short.capSubst {c M : ℕ} (hc : 2 * M + 3 ≤ c) : ∀ (n : ℕ) (ps : List (AccTerm × AccTerm)), ps.length ≤ n →
    GoodPairs h c M ps → (ps.map fun q => (frameOf q.1).map Prod.snd).Nodup →
    ∀ (top : ℕ) (m : AccTerm), Short h c M top m → Short h c M top (capSubst ps m)
  | _, [], _, _, _, top, m, hm => by rw [capSubst_nil]; exact hm
  | 0, _ :: _, hl, _, _, _, _, _ => absurd hl (by simp)
  | n + 1, (a, b) :: rest, hl, hG, hnd, top, m, hm => by
      obtain ⟨P, j, hfa, hP, ⟨UP, hUP, hPe, hPs⟩, topb, hj, hb⟩ := hG (a, b) List.mem_cons_self
      have hs : pairSubst a b = AccTerm.subst j (.mul (.inv P) b) := by simp [pairSubst, hfa]
      rw [capSubst_cons, Function.comp_apply]
      have hstep : ∀ (t : ℕ) (x : AccTerm), Short h c M t x → Short h c M t (pairSubst a b x) := by
        intro t x hx
        rw [hs]
        exact hx.subst hUP hPe hPs hb hj hc
      have hne : ∀ r ∈ rest, ∀ Q k, frameOf r.1 = some (Q, k) → k ≠ j := by
        intro r hr Q k hk e
        apply (List.nodup_cons.mp hnd).1
        rw [List.mem_map]
        exact ⟨r, hr, by simp only [hk, hfa, e, Option.map_some]⟩
      refine Short.capSubst hc n _ (by simp at hl ⊢; omega) (fun r hr => ?_) ?_ top _ (hstep top m hm)
      · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        obtain ⟨Pk, jk, hfk, hPk, hPks, topk, hjk, hbk⟩ := hG r0 (List.mem_cons_of_mem _ hr0)
        refine ⟨Pk, jk, ?_, hPk, hPks, topk, hjk, hstep topk _ hbk⟩
        rw [hs, frameOf_subst _ _ _ _ _ hfk (hne r0 hr0 Pk jk hfk),
          AccTerm.subst_of_not_mem j _ Pk (by rw [hPk]; exact List.not_mem_nil)]
      · have e : ((rest.map fun r => (pairSubst a b r.1, pairSubst a b r.2)).map
            fun q => (frameOf q.1).map Prod.snd) = rest.map fun q => (frameOf q.1).map Prod.snd := by
          rw [List.map_map]
          refine List.map_congr_left fun r hr0 => ?_
          obtain ⟨Pk, jk, hfk, -⟩ := hG r (List.mem_cons_of_mem _ hr0)
          simp only [Function.comp_apply, hs, frameOf_subst _ _ _ _ _ hfk (hne r hr0 Pk jk hfk), hfk,
            Option.map_some]
        rw [e]
        exact (List.nodup_cons.mp hnd).2

end Short

/-! ## The members of the selections -/

section Members

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The members of a selection**: those of its references, in order. -/
def selMembers {G : Type} : DecoSel R G → List G
  | .lit _ => []
  | .ref _ g _ => [g]
  | .cat x y => selMembers x ++ selMembers y
  | .dupRef _ _ g _ => [g]

/-- The members of a mapped selection are the mapped members. -/
theorem selMembers_map {G G' : Type} (f : G → G') : ∀ σ : DecoSel R G, selMembers (σ.map f) = (selMembers σ).map f
  | .lit _ => rfl
  | .ref _ _ _ => rfl
  | .cat x y => by simp [DecoSel.map, selMembers, selMembers_map f x, selMembers_map f y]
  | .dupRef _ _ _ _ => rfl

/-- The members of concatenated selections are the concatenated members. -/
theorem selMembers_catSels {G : Type} : ∀ xs : List (DecoSel R G), selMembers (catSels xs) = xs.flatMap selMembers
  | [] => rfl
  | x :: xs => by simp [catSels, selMembers, selMembers_catSels xs]

/-- A member of a zip of references comes from a member of the list. -/
theorem mem_zipWith_ref {G : Type} {α : Type} (f : α → ℕ) (o : α → Bool) :
    ∀ (l : List α) (ms : List G) {x : DecoSel R G}, x ∈ List.zipWith (fun s g => DecoSel.ref (f s) g (o s)) l ms →
      ∃ s g, g ∈ ms ∧ x = .ref (f s) g (o s)
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | s :: l, g :: ms, x, h => by
      rw [List.zipWith_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨s, g, List.mem_cons_self, rfl⟩
      · obtain ⟨s', g', hg', rfl⟩ := mem_zipWith_ref f o l ms h
        exact ⟨s', g', List.mem_cons_of_mem _ hg', rfl⟩

/-- The members of the runs of a port are among the members given. -/
theorem mem_selMembers_runSel {G : Type} (segs : ℕ → List (ℕ × Bool)) (q : ℕ × Bool) (ms : List G) {m : G}
    (hm : m ∈ selMembers (runSel (R := R) segs q ms)) : m ∈ ms := by
  rw [runSel, selMembers_catSels, List.mem_flatMap] at hm
  obtain ⟨x, hx, hmx⟩ := hm
  obtain ⟨s, g, hg, rfl⟩ := mem_zipWith_ref (fun s : ℕ × Bool => s.1) (fun s => s.2) _ ms hx
  simp only [selMembers, List.mem_singleton] at hmx
  subst hmx
  exact hg

/-- The members of the segments of a list are among the members given. -/
theorem mem_selMembers_segSel {G : Type} (l : List (ℕ × Bool × Bool × ℕ)) (ms : List G) {m : G}
    (hm : m ∈ selMembers (segSel (R := R) l ms)) : m ∈ ms := by
  rw [segSel, selMembers_catSels, List.mem_flatMap] at hm
  obtain ⟨x, hx, hmx⟩ := hm
  obtain ⟨s, g, hg, rfl⟩ := mem_zipWith_ref (fun s : ℕ × Bool × Bool × ℕ => s.1) (fun s => s.2.1) l ms hx
  simp only [selMembers, List.mem_singleton] at hmx
  subst hmx
  exact hg

end Members

end SymPlGH.Record.Direct
