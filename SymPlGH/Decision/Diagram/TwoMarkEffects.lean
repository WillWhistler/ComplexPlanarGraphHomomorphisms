module

public import SymPlGH.Decision.Diagram.TwoMarkPlanar
public import SymPlGH.Decision.Diagram.PlaneEffects

@[expose] public section

attribute [local simp] Function.swap

/-!
# Drawn two-mark tables are typed plane effects

Theorem 41.3 (for any passing candidate the spaces contain the relevant replica diagrams) and Section 43
(every two-mark class table occurs: join the edge ends of each inner vertex and its weight by the coordinate
spider and the ends at each mark into an A output without a
weight): **the two-mark table of every drawn graph is a typed plane
effect** of its edge weight and its vertex weights (`twoMark_mem_planeEffects`). Every port carries a
sort (`srt`: in Section 43 the sort `X` on the edges of the graph and `A` on the apex edges; in a
bipartite datum the two ends of an edge have the sorts of the two shores), the edge weight lies on
the pair of sorts of the ends of each edge, sorts have duals (`dl`, an involution; the cups join a
sort with its dual), the output sort `sA` is self-dual, and spiders are needed only at the rotation
rows of the vertices.

The apex network of `TwoMarkPlanar` is evaluated in the planar class `EffClass` of states which
are, as functions of the port colours, either a plane effect (`Deg0`), or linear in the apex
matrix `Q` through a plane effect on an **annulus** (`Deg1`): one boundary carries the two strands
of `Q`, the other the ports, and the `k` strands crossing a fixed arc between them are summed
(`zsum`), each crossing strand weighted by the cup of its sort (`wz`), or homogeneous of degree at
least two in `Q`. Linear states on a disk with the strands
of `Q` at a fixed position are not closed under the cap of two ports enclosing that position; the
annular form is, since rotating the ports across the arc adds one crossing strand; a strand of sort
`s` on the near side has the sort `dl s` on the far side. The crossing
strands are closed by the cups `diag (g s)` on `[s, dl s]` and opened by the caps `pairD (g' s)` with
`g' s c * g s c = 1`; at the sort `X` of the parity palette the cup is not the coordinate one.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Diagram

open PlanarHom SymPlGH SymPlGH.Record.Direct
open scoped BigOperators

section Class

variable {σ E0 C K : Type} [DecidableEq E0] [Fintype C] [DecidableEq C] [Field K]

/-- The colours read by a list of ports. -/
def reads (w : List (Port E0)) (a : E0 ⊕ Fin 2 → C × C) : List C :=
  w.map fun p => readEnd p.2 (a p.1)

/-- The sorts of a list of ports. -/
def psorts (srt : Port E0 → σ) (w : List (Port E0)) : List σ := w.map srt

/-- The pair effect `[a = b] · v a` on two colours. -/
def pairD (v : C → K) : List C → K
  | [a, b] => if a = b then v a else 0
  | _ => 0

/-- The weight of crossing strands of sorts `ζ` at the colours `z`. -/
def wz (g : σ → C → K) (ζ : List σ) (z : List C) : K := (List.zipWith g ζ z).prod

variable {Ws : σ → σ → Set (Matrix C C K)} {Adm : List σ → (C → K) → Prop}

/-- **The planar class of typed plane effects** on the apex network. -/
def EffClass (S : UPlaneEffects σ C K Ws Adm) (srt : Port E0 → σ) (dl : σ → σ) (sA : σ)
    (g : σ → C → K)
    (w : List (Port E0)) (f : (E0 ⊕ Fin 2 → C × C) → Matrix C C K → K) : Prop :=
  LocalState Prod.fst w f ∧
    ((∃ t, S.mem (psorts srt w) t ∧ ∀ a Q, f a Q = t (reads w a)) ∨
      (∃ (ζ : List σ) (u : List C → K), S.mem (sA :: sA :: (ζ ++ psorts srt w ++ (ζ.map dl).reverse)) u ∧
        ∀ a Q, f a Q = ∑ x, ∑ y, Q x y *
          zsum ζ.length fun z => wz g ζ z * u (x :: y :: (z ++ reads w a ++ z.reverse))) ∨
      (∃ d, 2 ≤ d ∧ ∀ a (s : K) Q, f a (s • Q) = s ^ d * f a Q))

omit [DecidableEq E0] [Fintype C] [DecidableEq C] in
/-- The reads of a concatenation of port lists is the concatenation of the reads. -/
theorem reads_append (w w' : List (Port E0)) (a : E0 ⊕ Fin 2 → C × C) :
    reads w (a) ++ reads w' a = reads (w ++ w') a := by simp [reads]

omit [DecidableEq E0] [Fintype C] [DecidableEq C] in
/-- Reading the ports of a list gives one value per port. -/
@[simp] theorem length_reads (w : List (Port E0)) (a : E0 ⊕ Fin 2 → C × C) :
    (reads w a).length = w.length := by simp [reads]

/-- The sorts of a list of ports have its length. -/
@[simp] theorem length_psorts (srt : Port E0 → σ) (w : List (Port E0)) :
    (psorts srt w).length = w.length := by simp [psorts]

/-- The sorts of an append of port lists are the appended sorts. -/
theorem psorts_append (srt : Port E0 → σ) (w w' : List (Port E0)) :
    psorts srt (w ++ w') = psorts srt w ++ psorts srt w' := by simp [psorts]

/-- The sorts of a port followed by a list are its sort followed by the sorts of the list. -/
theorem psorts_cons (srt : Port E0 → σ) (p : Port E0) (w : List (Port E0)) :
    psorts srt (p :: w) = srt p :: psorts srt w := rfl

omit [DecidableEq E0] [Fintype C] [DecidableEq C] in
/-- Reading the ports of a list depends only on the assignment at their edges. -/
theorem reads_congr (w : List (Port E0)) {a a' : E0 ⊕ Fin 2 → C × C}
    (h : ∀ p ∈ w, a p.1 = a' p.1) : reads w a = reads w a' :=
  List.map_congr_left fun p hp => by rw [h p hp]

/-- The weight of an extended list of sorts and colours is the weight times the new factor. -/
theorem wz_append (g : σ → C → K) (ζ : List σ) (z : List C) (s : σ) (c : C)
    (h : ζ.length = z.length) : wz g (ζ ++ [s]) (z ++ [c]) = wz g ζ z * g s c := by
  simp [wz, List.zipWith_append h]

/-- Inserting a list into a list cut at the length of its first part. -/
theorem take_ins_drop {α : Type} (A B M : List α) {i : ℕ} (h : A.length = i) :
    (A ++ B).take i ++ M ++ (A ++ B).drop i = A ++ M ++ B := by
  subst h; simp

omit [DecidableEq E0] [Fintype C] [DecidableEq C] in
/-- The value of an inserted effect on a list cut in three. -/
theorem insert_apply (t s : List C → K) (A B D : List C) {i m : ℕ} (hA : A.length = i)
    (hB : B.length = m) :
    t ((A ++ B ++ D).take i ++ (A ++ B ++ D).drop (i + m)) * s (((A ++ B ++ D).drop i).take m) =
      t (A ++ D) * s B := by
  subst hA hB
  rw [List.append_assoc, List.take_left' rfl, List.drop_left' rfl, List.take_left' rfl,
    show A.length + B.length = (A ++ B).length by simp, ← List.append_assoc, List.drop_left' rfl]

variable (S : UPlaneEffects σ C K Ws Adm) (srt : Port E0 → σ) (dl : σ → σ) (sA : σ)
  (g g' : σ → C → K)

/-- **Rotation of the ports.** -/
theorem effClass_rotate (hcapE : ∀ s, S.mem [s, dl s] (pairD (g' s)))
    (hgg : ∀ s c, g' s c * g s c = 1) (p : Port E0) (w : List (Port E0))
    (f : (E0 ⊕ Fin 2 → C × C) → Matrix C C K → K) (h : EffClass S srt dl sA g (p :: w) f) :
    EffClass S srt dl sA g (w ++ [p]) f := by
  obtain ⟨hloc, h0 | h1 | h2⟩ := h
  · refine ⟨fun c c' hc => hloc c c' fun q hq => hc q (by simpa [or_comm] using hq), ?_⟩
    obtain ⟨t, ht, hf⟩ := h0
    refine Or.inl ⟨fun l => t (l.rotate w.length), ?_, fun a Q => ?_⟩
    · have := S.rot _ _ t ht
      simpa [psorts] using this
    · rw [hf]
      dsimp only
      rw [← reads_append, show reads [p] a = [readEnd p.2 (a p.1)] from rfl,
        ← length_reads w a, List.rotate_append_length_eq]
      rfl
  · refine ⟨fun c c' hc => hloc c c' fun q hq => hc q (by simpa [or_comm] using hq), ?_⟩
    obtain ⟨ζ, u, hu, hf⟩ := h1
    set s := srt p with hs
    let δ : List C → K := pairD (g' s)
    let i := w.length + 3 + ζ.length
    have hL : sA :: sA :: (ζ ++ psorts srt (p :: w) ++ (ζ.map dl).reverse) =
        (sA :: sA :: (ζ ++ s :: psorts srt w)) ++ (ζ.map dl).reverse := by simp [psorts_cons, hs]
    have hi : (sA :: sA :: (ζ ++ s :: psorts srt w)).length = i := by
      simp [i]; omega
    have hu' := S.insert _ [s, dl s] u δ i (by rw [hL]; simp [i]; omega) hu (hcapE s)
    rw [hL, take_ins_drop _ _ _ hi] at hu'
    refine Or.inr (Or.inl ⟨ζ ++ [s], fun l => u (l.take i ++ l.drop (i + 2)) * δ ((l.drop i).take 2),
      ?_, fun a Q => ?_⟩)
    · convert hu' using 2
      simp [psorts, hs]
    · rw [hf a Q]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      rw [show (ζ ++ [s]).length = ζ.length + 1 by simp]
      simp only [zsum]
      refine zsum_congr ζ.length fun z hz => ?_
      symm
      have key : ∀ c, x :: y :: (z ++ [c] ++ reads (w ++ [p]) a ++ (z ++ [c]).reverse) =
          x :: y :: (z ++ [c] ++ reads w a) ++ [readEnd p.2 (a p.1), c] ++ z.reverse := by
        intro c; simp [reads]
      have hlen : ∀ c, (x :: y :: (z ++ [c] ++ reads w a)).length = i := by
        intro c; simp [hz, i]; omega
      rw [Finset.sum_congr rfl fun c _ => by
        rw [key c, insert_apply u δ _ [readEnd p.2 (a p.1), c] z.reverse (m := 2) (hlen c) rfl,
          wz_append g ζ z s c hz.symm]]
      simp only [δ, pairD]
      rw [Finset.sum_eq_single (readEnd p.2 (a p.1))]
      · simp only [ite_true]
        rw [show ∀ A B G G' : K, A * G * (B * G') = A * B * (G' * G) from fun _ _ _ _ => by ring,
          hgg, mul_one]
        simp [reads]
      · intro c _ hc; simp [Ne.symm hc]
      · simp
  · refine ⟨fun c c' hc => hloc c c' fun q hq => hc q (by simpa [or_comm] using hq), ?_⟩
    exact Or.inr (Or.inr h2)

omit [DecidableEq E0] [Fintype C] [DecidableEq C] in
/-- A function of the port readings alone is homogeneous of degree zero in the matrix. -/
theorem hom_of_deg0 {w : List (Port E0)} {f : (E0 ⊕ Fin 2 → C × C) → Matrix C C K → K}
    {t : List C → K} (hf : ∀ a Q, f a Q = t (reads w a)) :
    ∀ a (s : K) Q, f a (s • Q) = s ^ 0 * f a Q := fun a s Q => by rw [hf, hf]; simp

omit [DecidableEq E0] [DecidableEq C] in
/-- A function linear in the matrix entries is homogeneous of degree one. -/
theorem hom_of_deg1 {f : (E0 ⊕ Fin 2 → C × C) → Matrix C C K → K}
    {F : C → C → (E0 ⊕ Fin 2 → C × C) → K}
    (hf : ∀ a Q, f a Q = ∑ x, ∑ y, Q x y * F x y a) :
    ∀ a (s : K) Q, f a (s • Q) = s ^ 1 * f a Q := fun a s Q => by
  rw [hf, hf, pow_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- Every member is homogeneous in `Q`. -/
theorem effClass_hom {w : List (Port E0)} {f : (E0 ⊕ Fin 2 → C × C) → Matrix C C K → K}
    (h : EffClass S srt dl sA g w f) : ∃ d, ∀ a (s : K) Q, f a (s • Q) = s ^ d * f a Q := by
  obtain ⟨-, ⟨t, -, hf⟩ | ⟨ζ, u, -, hf⟩ | ⟨d, -, hd⟩⟩ := h
  · exact ⟨0, hom_of_deg0 hf⟩
  · exact ⟨1, hom_of_deg1 hf⟩
  · exact ⟨d, hd⟩

omit [DecidableEq E0] [Fintype C] [DecidableEq C] in
/-- The product of local states on two port lists is a local state on their append. -/
theorem localState_append {w w' : List (Port E0)} {f g : (E0 ⊕ Fin 2 → C × C) → Matrix C C K → K}
    (hf : LocalState Prod.fst w f) (hg : LocalState Prod.fst w' g) :
    LocalState Prod.fst (w ++ w') fun a => f a * g a := fun c c' hc => by
  show f c * g c = f c' * g c'
  rw [hf c c' fun p hp => hc p (List.mem_append_left _ hp),
    hg c c' fun p hp => hc p (List.mem_append_right _ hp)]

/-- **Tensor product** of two members. -/
theorem effClass_tensor (w w' : List (Port E0)) (f f' : (E0 ⊕ Fin 2 → C × C) → Matrix C C K → K)
    (hf : EffClass S srt dl sA g w f) (hg : EffClass S srt dl sA g w' f') :
    EffClass S srt dl sA g (w ++ w') fun a => f a * f' a := by
  refine ⟨localState_append hf.1 hg.1, ?_⟩
  have high : ∀ d d', (∀ a (s : K) Q, f a (s • Q) = s ^ d * f a Q) →
      (∀ a (s : K) Q, f' a (s • Q) = s ^ d' * f' a Q) → 2 ≤ d + d' →
      ∃ e, 2 ≤ e ∧ ∀ a (s : K) Q, (f a * f' a) (s • Q) = s ^ e * (f a * f' a) Q :=
    fun d d' hd hd' hle => ⟨d + d', hle, fun a s Q => by
      simp only [Pi.mul_apply, hd, hd', pow_add]; ring⟩
  obtain ⟨d, hd⟩ := effClass_hom S srt dl sA g hf
  obtain ⟨d', hd'⟩ := effClass_hom S srt dl sA g hg
  obtain ⟨-, ⟨t, ht, hft⟩ | ⟨ζ, u, hu, hfu⟩ | ⟨e, he, hfe⟩⟩ := hf <;>
    obtain ⟨-, ⟨t', ht', hgt⟩ | ⟨ζ', u', hu', hgu⟩ | ⟨e', he', hge⟩⟩ := hg
  · refine Or.inl ⟨_, by simpa [psorts_append] using S.juxt ht ht', fun a Q => ?_⟩
    simp only [Pi.mul_apply, hft, hgt, ← reads_append]
    rw [List.take_left' (length_reads w a), List.drop_left' (length_reads w a)]
  · set i := 2 + ζ'.length with hi
    have hL : sA :: sA :: (ζ' ++ psorts srt w' ++ (ζ'.map dl).reverse) =
        (sA :: sA :: ζ') ++ (psorts srt w' ++ (ζ'.map dl).reverse) := by simp
    have hli : (sA :: sA :: ζ').length = i := by simp [hi]; omega
    have h := S.insert _ _ u' t i (by rw [hL]; simp [hi]; omega) hu' ht
    rw [hL, take_ins_drop _ _ _ hli] at h
    refine Or.inr (Or.inl ⟨ζ', fun l => u' (l.take i ++ l.drop (i + w.length)) *
      t ((l.drop i).take w.length), ?_, fun a Q => ?_⟩)
    · convert h using 2
      · simp [psorts_append]
      · simp
    · simp only [Pi.mul_apply, hft, hgu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [mul_left_comm, mul_zsum]
      congr 1
      refine zsum_congr ζ'.length fun z hz => ?_
      have key : x :: y :: (z ++ reads (w ++ w') a ++ z.reverse) =
          (x :: y :: z) ++ reads w a ++ (reads w' a ++ z.reverse) := by
        rw [← reads_append]; simp
      rw [key, insert_apply u' t _ _ _ (by simp [hz, hi]; omega) (length_reads w a)]
      simp only [List.append_assoc, List.cons_append]
      ring
  · exact Or.inr (Or.inr (high _ _ (hom_of_deg0 hft) hge (by omega)))
  · set i := 2 + ζ.length + w.length with hi
    have hL : sA :: sA :: (ζ ++ psorts srt w ++ (ζ.map dl).reverse) =
        (sA :: sA :: (ζ ++ psorts srt w)) ++ (ζ.map dl).reverse := by simp
    have hli : (sA :: sA :: (ζ ++ psorts srt w)).length = i := by simp [hi]; omega
    have h := S.insert _ _ u t' i (by rw [hL]; simp [hi]; omega) hu ht'
    rw [hL, take_ins_drop _ _ _ hli] at h
    refine Or.inr (Or.inl ⟨ζ, fun l => u (l.take i ++ l.drop (i + w'.length)) *
      t' ((l.drop i).take w'.length), ?_, fun a Q => ?_⟩)
    · convert h using 2
      · simp [psorts_append]
      · simp
    · simp only [Pi.mul_apply, hgt, hfu, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [mul_assoc, zsum_mul]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      refine zsum_congr ζ.length fun z hz => ?_
      have key : x :: y :: (z ++ reads (w ++ w') a ++ z.reverse) =
          (x :: y :: (z ++ reads w a)) ++ reads w' a ++ z.reverse := by
        rw [← reads_append]; simp
      rw [key, insert_apply u t' _ _ _ (by simp [hz, hi]; omega) (length_reads w' a)]
      simp only [List.append_assoc, List.cons_append]
      ring
  · exact Or.inr (Or.inr (high _ _ (hom_of_deg1 hfu) (hom_of_deg1 hgu) le_rfl))
  · exact Or.inr (Or.inr (high _ _ (hom_of_deg1 hfu) hge (by omega)))
  · exact Or.inr (Or.inr (high _ _ hfe hd' (by omega)))
  · exact Or.inr (Or.inr (high _ _ hfe hd' (by omega)))
  · exact Or.inr (Or.inr (high _ _ hfe hge (by omega)))

omit [Fintype C] [DecidableEq C] in
/-- Updating the assignment at a fresh edge changes exactly the readings of the two ports on it. -/
theorem reads_update (w w' : List (Port E0)) (p q : Port E0) (hpq : p.1 = q.1)
    (hfresh : p.1 ∉ (w ++ w').map Prod.fst) (a : E0 ⊕ Fin 2 → C × C) (v : C × C) :
    reads (w ++ p :: q :: w') (Function.update a p.1 v) =
      reads w a ++ readEnd p.2 v :: readEnd q.2 v :: reads w' a := by
  have hw : ∀ r ∈ w ++ w', r.1 ≠ p.1 := fun r hr h => hfresh (List.mem_map.mpr ⟨r, hr, h⟩)
  simp only [reads, List.map_append, List.map_cons, Function.update_self, ← hpq]
  congr 1
  · exact List.map_congr_left fun r hr => by
      rw [Function.update_of_ne (hw r (List.mem_append_left _ hr))]
  · congr 2
    exact List.map_congr_left fun r hr => by
      rw [Function.update_of_ne (hw r (List.mem_append_right _ hr))]

omit [DecidableEq E0] [DecidableEq C] in
/-- A fourfold sum may be reordered. -/
theorem sum_swap4 (F : C → C → C → C → K) :
    ∑ a, ∑ b, ∑ x, ∑ y, F a b x y = ∑ x, ∑ y, ∑ a, ∑ b, F a b x y :=
  calc ∑ a, ∑ b, ∑ x, ∑ y, F a b x y = ∑ a, ∑ x, ∑ b, ∑ y, F a b x y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ a, ∑ b, ∑ y, F a b x y := Finset.sum_comm
    _ = ∑ x, ∑ a, ∑ y, ∑ b, F a b x y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ a, ∑ b, F a b x y := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq E0] [DecidableEq C] in
/-- Summing an edge variable read at both ends. -/
theorem sum_edge (ω : Matrix C C K) (p q : Port E0) (hpq : p.2 = !q.2) (F : C → C → K) :
    ∑ v : C × C, ω v.1 v.2 * F (readEnd p.2 v) (readEnd q.2 v) =
      ∑ a, ∑ b, (if p.2 then ω else ω.transpose) a b * F a b := by
  rw [Fintype.sum_prod_type]
  rcases hb : p.2 with _ | _ <;> rw [hb] at hpq
  · have hq : q.2 = true := by simpa using hpq
    simp only [hq, readEnd, ite_true, Bool.false_eq_true, ite_false, Matrix.transpose_apply]
    exact Finset.sum_comm
  · have hq : q.2 = false := by simpa using hpq
    simp [hq, readEnd]

omit [DecidableEq E0] [Fintype C] in
/-- The weight matrix at an apex edge, or its transpose, lies in the space of the corresponding
    sorts. -/
theorem apexWeight_mem (W : Matrix C C K) (e : E0 ⊕ Fin 2)
    (hW : ∀ e, W ∈ Ws (srt (.inl e, true)) (srt (.inl e, false)))
    (hWt : ∀ e, W.transpose ∈ Ws (srt (.inl e, false)) (srt (.inl e, true)))
    (h1 : ∀ i b, (1 : Matrix C C K) ∈ Ws (srt (.inr i, b)) (srt (.inr i, !b))) (b : Bool) :
    (if b then (Sum.elim (fun _ => W) (fun _ => (1 : Matrix C C K)) e) else
      (Sum.elim (fun _ => W) (fun _ => (1 : Matrix C C K)) e).transpose) ∈
        Ws (srt (e, b)) (srt (e, !b)) := by
  rcases e with e | e <;> cases b
  · simpa using hWt e
  · simpa using hW e
  · simpa using h1 e false
  · simpa using h1 e true

/-- **The cap of two adjacent ends of one edge.** -/
theorem effClass_cap (W : Matrix C C K)
    (hW : ∀ e, W ∈ Ws (srt (.inl e, true)) (srt (.inl e, false)))
    (hWt : ∀ e, W.transpose ∈ Ws (srt (.inl e, false)) (srt (.inl e, true)))
    (h1 : ∀ i b, (1 : Matrix C C K) ∈ Ws (srt (.inr i, b)) (srt (.inr i, !b)))
    (w w' : List (Port E0)) (p q : Port E0)
    (f : (E0 ⊕ Fin 2 → C × C) → Matrix C C K → K) (hpq : p.1 = q.1 ∧ p.2 = !q.2)
    (hfresh : p.1 ∉ (w ++ w').map Prod.fst) (hf : EffClass S srt dl sA g (w ++ p :: q :: w') f) :
    EffClass S srt dl sA g (w ++ w') fun c =>
      weightedSum (apexWeight W) p.1 fun v => f (Function.update c p.1 v) := by
  set ω := Sum.elim (fun _ => W) (fun _ => (1 : Matrix C C K)) p.1 with hω
  set Ω := if p.2 then ω else ω.transpose with hΩ
  have hq : q = (p.1, !p.2) := by
    obtain ⟨h1', h2'⟩ := hpq
    ext
    · exact h1'.symm
    · rw [h2', Bool.not_not]
  have hΩmem : Ω ∈ Ws (srt p) (srt q) := by
    rw [hq]; exact apexWeight_mem srt W p.1 hW hWt h1 p.2
  have value : ∀ c Q, (weightedSum (apexWeight W) p.1 fun v => f (Function.update c p.1 v)) Q =
      ∑ v : C × C, ω v.1 v.2 * f (Function.update c p.1 v) Q := by
    intro c Q
    simp only [weightedSum_apply, Finset.sum_apply, Pi.mul_apply, apexWeight, ω]
  have hloc : LocalState Prod.fst (w ++ w')
      (fun c => weightedSum (apexWeight W) p.1 fun v => f (Function.update c p.1 v)) := by
    intro c c' hc
    funext Q
    beta_reduce
    rw [value, value]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hf.1 _ _ fun r hr => ?_]
    by_cases he : r.1 = p.1
    · rw [he]; simp
    · rw [Function.update_of_ne he, Function.update_of_ne he]
      refine hc r ?_
      simp only [List.mem_append, List.mem_cons] at hr ⊢
      rcases hr with hr | rfl | rfl | hr
      · exact Or.inl hr
      · exact absurd rfl he
      · exact absurd hpq.1.symm he
      · exact Or.inr hr
  have hsorts : psorts srt (w ++ p :: q :: w') =
      psorts srt w ++ srt p :: srt q :: psorts srt w' := by
    simp [psorts_append, psorts_cons]
  refine ⟨hloc, ?_⟩
  obtain ⟨-, ⟨t, ht, hft⟩ | ⟨ζ, u, hu, hfu⟩ | ⟨d, hd, hfd⟩⟩ := hf
  · refine Or.inl ⟨fun l => ∑ a, ∑ b, Ω a b * t (l.take w.length ++ a :: b :: l.drop w.length),
      ?_, fun c Q => ?_⟩
    · have hl : (psorts srt w).length = w.length := length_psorts srt w
      have ht' : S.mem ((psorts srt (w ++ w')).take w.length ++ srt p :: srt q ::
          (psorts srt (w ++ w')).drop w.length) t := by
        rw [psorts_append, List.take_left' hl, List.drop_left' hl, ← hsorts]; exact ht
      exact S.cap _ t (srt p) (srt q) Ω hΩmem w.length (by simp) ht'
    · beta_reduce
      rw [value]
      simp only [hft, reads_update w w' p q hpq.1 hfresh]
      rw [sum_edge ω p q hpq.2 (fun a b => t (reads w c ++ a :: b :: reads w' c))]
      rw [← reads_append, List.take_left' (length_reads w c), List.drop_left' (length_reads w c)]
  · set i := 2 + ζ.length + w.length with hi
    refine Or.inr (Or.inl ⟨ζ, fun l => ∑ a, ∑ b, Ω a b * u (l.take i ++ a :: b :: l.drop i),
      ?_, fun c Q => ?_⟩)
    · have hA : (sA :: sA :: (ζ ++ psorts srt w)).length = i := by simp [hi]; omega
      have hu' : S.mem ((sA :: sA :: (ζ ++ psorts srt w) ++
          (psorts srt w' ++ (ζ.map dl).reverse)).take i ++ srt p :: srt q ::
            (sA :: sA :: (ζ ++ psorts srt w) ++ (psorts srt w' ++ (ζ.map dl).reverse)).drop i) u := by
        rw [List.take_left' hA, List.drop_left' hA]
        convert hu using 1
        rw [hsorts]; simp
      have e : sA :: sA :: (ζ ++ psorts srt (w ++ w') ++ (ζ.map dl).reverse) =
          sA :: sA :: (ζ ++ psorts srt w) ++ (psorts srt w' ++ (ζ.map dl).reverse) := by
        simp [psorts_append]
      rw [e]
      exact S.cap _ u (srt p) (srt q) Ω hΩmem i (by simp [hi]; omega) hu'
    · beta_reduce
      rw [value]
      simp only [hfu, reads_update w w' p q hpq.1 hfresh]
      rw [sum_edge ω p q hpq.2 (fun a b => ∑ x, ∑ y, Q x y *
        zsum ζ.length fun z =>
          wz g ζ z * u (x :: y :: (z ++ (reads w c ++ a :: b :: reads w' c) ++ z.reverse)))]
      have inner : ∀ x y, zsum ζ.length (fun z => ∑ a, ∑ b, wz g ζ z * (Ω a b *
            u ((x :: y :: (z ++ reads (w ++ w') c ++ z.reverse)).take i ++ a :: b ::
              (x :: y :: (z ++ reads (w ++ w') c ++ z.reverse)).drop i))) =
          ∑ a, ∑ b, Ω a b * zsum ζ.length (fun z => wz g ζ z *
            u (x :: y :: (z ++ (reads w c ++ a :: b :: reads w' c) ++ z.reverse))) := by
        intro x y
        rw [zsum_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [zsum_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_zsum]
        refine zsum_congr _ fun z hz => ?_
        have key : x :: y :: (z ++ reads (w ++ w') c ++ z.reverse) =
            (x :: y :: (z ++ reads w c)) ++ (reads w' c ++ z.reverse) := by
          rw [← reads_append]; simp
        have hl : (x :: y :: (z ++ reads w c)).length = i := by simp [hz, hi]; omega
        rw [key, List.take_left' hl, List.drop_left' hl]
        simp only [List.append_assoc, List.cons_append]
        ring
      simp only [inner, Finset.mul_sum]
      rw [sum_swap4]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
  · refine Or.inr (Or.inr ⟨d, hd, fun c s Q => ?_⟩)
    show (weightedSum (apexWeight W) p.1 fun v => f (Function.update c p.1 v)) (s • Q) =
      s ^ d * (weightedSum (apexWeight W) p.1 fun v => f (Function.update c p.1 v)) Q
    rw [value, value, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hfd]; ring

omit [DecidableEq E0] [Fintype C] [DecidableEq C] in
/-- Applying a product of a list of functionals to `Q` is the product of the applications. -/
theorem list_prod_apply {α : Type} (l : List α) (h : α → Matrix C C K → K) (Q : Matrix C C K) :
    (l.map h).prod Q = (l.map fun x => h x Q).prod := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

omit [DecidableEq E0] [Fintype C] [DecidableEq C] [Field K] in
/-- A function of the readings of a port list is a local state on it. -/
theorem localState_of_reads {w : List (Port E0)} {f : (E0 ⊕ Fin 2 → C × C) → Matrix C C K → K}
    {h : List C → Matrix C C K → K} (hf : ∀ a, f a = h (reads w a)) : LocalState Prod.fst w f :=
  fun c c' hc => by rw [hf, hf, reads_congr w hc]

/-- The spider states at admissible rows are members. -/
theorem spiderState_mem {u : C → K} (w : List (Port E0)) (hu : Adm (psorts srt w) u) :
    EffClass S srt dl sA g w (spiderState u w) := by
  have hval : ∀ a Q, spiderState u w a Q = spiderEff u (reads w a) := by
    intro a Q
    simp only [spiderState, spiderEff, spiderOn, Finset.sum_apply, Pi.mul_apply, list_prod_apply,
      reads, List.map_map, Function.comp_def]
    refine Finset.sum_congr rfl fun c _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    congr 1
    exact List.map_congr_left fun p _ => by split_ifs <;> rfl
  exact ⟨localState_of_reads (h := fun l _ => spiderEff u l) fun a => funext (hval a),
    Or.inl ⟨_, S.spider _ u hu, hval⟩⟩

/-- The apex state is a member, on an annulus with one crossing strand of the sort `sA`. -/
theorem apexState_mem (hA : ∀ i, srt (.inr i, true) = sA) (hdlA : dl sA = sA)
    (hδ : S.mem [sA, sA] (pairD fun _ => 1)) (hcapE' : S.mem [sA, dl sA] (pairD (g' sA)))
    (hgg : ∀ c, g' sA c * g sA c = 1) :
    EffClass S srt dl sA g [((.inr 0, true) : Port E0), (.inr 1, true)] apexState := by
  have hcapE : S.mem [sA, sA] (pairD (g' sA)) := by rw [hdlA] at hcapE'; exact hcapE'
  let δ : List C → K := pairD fun _ => 1
  let δ' : List C → K := pairD (g' sA)
  have hin := S.insert [sA, sA] [sA, sA] δ δ' 1 (by simp) hδ hcapE
  have hout := S.insert [sA, sA] _ δ _ 1 (by simp) hδ hin
  let U : List C → K := fun l => δ (l.take 1 ++ l.drop (1 + 4)) *
    (fun l => δ (l.take 1 ++ l.drop (1 + 2)) * δ' ((l.drop 1).take 2)) ((l.drop 1).take 4)
  have hval : ∀ a Q, apexState (E0 := E0) a Q = ∑ x, ∑ y, Q x y * zsum [sA].length fun z =>
      wz g [sA] z * U (x :: y :: (z ++ reads [((.inr 0, true) : Port E0), (.inr 1, true)] a ++
        z.reverse)) := by
    intro a Q
    set r0 := (a (.inr 0)).1 with hr0
    set r1 := (a (.inr 1)).1 with hr1
    have e1 : ∀ x y, zsum [sA].length (fun z => wz g [sA] z * U (x :: y :: (z ++
        reads [((.inr 0, true) : Port E0), (.inr 1, true)] a ++ z.reverse))) =
        ∑ c, g sA c * ((if x = c then 1 else 0) * ((if y = r1 then 1 else 0) *
          (if c = r0 then g' sA c else 0))) := by
      intro x y
      simp [zsum, wz, reads, readEnd, U, δ, δ', pairD, r0, r1]
    simp only [e1, mul_ite, mul_zero]
    rw [Finset.sum_eq_single r0 (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [hx]) (by simp),
      Finset.sum_eq_single r1 (fun y _ hy => by simp [hy]) (by simp)]
    simp [apexState, r0, r1, mul_comm (g sA _) (g' sA _), hgg]
  have hsorts : [sA, sA].take 1 ++ ([sA, sA].take 1 ++ [sA, sA] ++ [sA, sA].drop 1) ++
      [sA, sA].drop 1 = sA :: sA :: ([sA] ++ psorts srt [((.inr 0, true) : Port E0), (.inr 1, true)] ++
        ([sA].map dl).reverse) := by
    simp [psorts, hA, hdlA]
  rw [hsorts] at hout
  refine ⟨localState_of_reads (h := fun l Q => ∑ x, ∑ y, Q x y * zsum [sA].length fun z =>
      wz g [sA] z * U (x :: y :: (z ++ l ++ z.reverse))) fun a => funext (hval a),
    Or.inr (Or.inl ⟨[sA], U, ?_, hval⟩)⟩
  exact S.ext _ _ _ hout fun l _ => rfl

end Class

section Final

variable {σ C K : Type} [Fintype C] [DecidableEq C] [Field K] {Ws : σ → σ → Set (Matrix C C K)}
  {Adm : List σ → (C → K) → Prop} (S : UPlaneEffects σ C K Ws Adm) (dl : σ → σ) (sA : σ)
  (g g' : σ → C → K)

/-- **The planar class of typed plane effects.** -/
theorem effClass_planar {E0 : Type} [DecidableEq E0] (srt : Port E0 → σ) (W : Matrix C C K)
    (hW : ∀ e, W ∈ Ws (srt (.inl e, true)) (srt (.inl e, false)))
    (hWt : ∀ e, W.transpose ∈ Ws (srt (.inl e, false)) (srt (.inl e, true)))
    (h1 : ∀ i b, (1 : Matrix C C K) ∈ Ws (srt (.inr i, b)) (srt (.inr i, !b)))
    (hcapE : ∀ s, S.mem [s, dl s] (pairD (g' s))) (hgg : ∀ s c, g' s c * g s c = 1) :
    PlanarClass (weightedSum (apexWeight W)) Prod.fst (fun p q : Port E0 => p.1 = q.1 ∧ p.2 = !q.2)
      (EffClass S srt dl sA g) where
  isLocal _ _ h := h.1
  unit := ⟨fun _ _ _ => rfl, Or.inl ⟨fun _ => 1, S.unit, fun _ _ => rfl⟩⟩
  rotate p w f h := effClass_rotate S srt dl sA g g' hcapE hgg p w f h
  tensor w w' f f' hf hg := effClass_tensor S srt dl sA g w w' f f' hf hg
  cap w w' p q f hpq hfresh hf := effClass_cap S srt dl sA g W hW hWt h1 w w' p q f hpq hfresh hf

/-- Closing the strands crossing the arc with the cups of their sorts, innermost first. -/
theorem mem_zsum_close (hcup : ∀ s, Matrix.diagonal (g s) ∈ Ws s (dl s)) :
    ∀ (ζ : List σ) (u : List C → K), S.mem (sA :: sA :: (ζ ++ (ζ.map dl).reverse)) u →
      S.mem [sA, sA] fun l => zsum ζ.length fun z => wz g ζ z * u (l.take 2 ++ (z ++ z.reverse)) := by
  intro ζ
  induction ζ using List.reverseRecOn with
  | nil =>
    intro u hu
    refine S.ext _ _ _ hu fun l hl => ?_
    have hl' := (colList_univ _ _).mp hl
    simp only [List.length_cons, List.length_nil] at hl'
    simp [zsum, wz, List.take_of_length_le (le_of_eq hl')]
  | append_singleton ζ s ih =>
    intro u hu
    have hA : (sA :: sA :: ζ).length = 2 + ζ.length := by simp; omega
    have hu' : S.mem ((sA :: sA :: ζ ++ (ζ.map dl).reverse).take (2 + ζ.length) ++ s :: dl s ::
        (sA :: sA :: ζ ++ (ζ.map dl).reverse).drop (2 + ζ.length)) u := by
      rw [List.take_left' hA, List.drop_left' hA]
      convert hu using 1
      simp
    have hcap := S.cap _ u s (dl s) _ (hcup s) (2 + ζ.length) (by simp; omega) hu'
    have hih := ih _ (by simpa using hcap)
    refine S.ext _ _ _ hih fun l hl0 => ?_
    have hl := (colList_univ _ _).mp hl0
    rw [show (ζ ++ [s]).length = ζ.length + 1 by simp]
    simp only [zsum]
    refine zsum_congr ζ.length fun z hz => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c (fun b _ hb => by simp [Matrix.diagonal_apply_ne _ (Ne.symm hb)])
      (by simp), Matrix.diagonal_apply_eq, wz_append g ζ z s c hz.symm]
    have hl2 : (l.take 2 ++ z).length = 2 + ζ.length := by
      simp only [List.length_cons, List.length_nil] at hl
      simp [hz, hl]
    rw [show l.take 2 ++ (z ++ z.reverse) = (l.take 2 ++ z) ++ z.reverse by simp,
      List.take_left' hl2, List.drop_left' hl2]
    simp [mul_assoc]

variable [CharZero K]

/-- **The two-mark table of every drawn graph is a typed plane effect** of its edge weight and its
vertex weights at the two outputs of the sort `sA` (Theorem 41.3, Section 43 and
Lemma 43.1), when the spiders at the rotation rows of the vertices are admissible. -/
theorem twoMark_mem_planeEffects {V E0 : Type} [Fintype V] [Fintype E0] [DecidableEq E0]
    (G : MultiGraph (Fin 2 ⊕ V) E0) (D : OrderedBoundaryDrawing G) (W : Matrix C C K)
    (wt : V → C → K) (srt : Port E0 → σ) (hdlA : dl sA = sA) (hA : ∀ i, srt (.inr i, true) = sA)
    (hW : ∀ e, W ∈ Ws (srt (.inl e, true)) (srt (.inl e, false)))
    (hWt : ∀ e, W.transpose ∈ Ws (srt (.inl e, false)) (srt (.inl e, true)))
    (h1 : ∀ i b, (1 : Matrix C C K) ∈ Ws (srt (.inr i, b)) (srt (.inr i, !b)))
    (hδ : S.mem [sA, sA] (pairD fun _ => 1))
    (hcapE : ∀ s, S.mem [s, dl s] (pairD (g' s))) (hcup : ∀ s, Matrix.diagonal (g s) ∈ Ws s (dl s))
    (hgg : ∀ s c, g' s c * g s c = 1)
    (hAdm : ∀ (u : Fin 2 ⊕ V) (w : List (Port E0)), w.Nodup →
      (∀ p, p ∈ w ↔ portAt G p = some u) → Adm (psorts srt w) (markWeight wt u)) :
    ∃ t, S.mem [sA, sA] t ∧ ∀ x y, t [x, y] = Negative.gval G W wt ![x, y] := by
  have hA' := twoMark_mem_of_planarClass G D W wt (EffClass S srt dl sA g)
    (effClass_planar S dl sA g g' srt W hW hWt h1 hcapE hgg)
    (fun u w hnd hrow => spiderState_mem S srt dl sA g w (hAdm u w hnd hrow))
    (apexState_mem S srt dl sA g g' hA hdlA hδ (hcapE sA) (hgg sA))
  set V : Matrix C C K → K := fun Q => ∑ x, ∑ y, Q x y * Negative.gval G W wt ![x, y] with hV
  let e : C → C → Matrix C C K := fun x y x' y' => if x' = x ∧ y' = y then 1 else 0
  have he : ∀ x y, V (e x y) = Negative.gval G W wt ![x, y] := by
    intro x y
    simp only [hV, e]
    rw [Finset.sum_eq_single x (fun x' _ h => by simp [h]) (by simp)]
    rw [Finset.sum_eq_single y (fun y' _ h => by simp [h]) (by simp)]
    simp
  have hlin : ∀ (s : K) Q, V (s • Q) = s * V Q := by
    intro s Q
    simp only [hV, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have zero_case : (∀ Q, V Q = 0) →
      ∃ t, S.mem [sA, sA] t ∧ ∀ x y, t [x, y] = Negative.gval G W wt ![x, y] :=
    fun h0 => ⟨fun _ => 0, S.zero _, fun x y => by rw [← he, h0]⟩
  obtain ⟨-, ⟨t, -, ht⟩ | ⟨ζ, u, hu, hu'⟩ | ⟨d, hd, hdeg⟩⟩ := hA'
  · refine zero_case fun Q => ?_
    by_cases hC : Nonempty C
    · obtain ⟨c⟩ := hC
      have h1' := ht (fun _ => (c, c)) Q
      have h0' := ht (fun _ => (c, c)) 0
      simp only [reads, List.map_nil] at h1' h0'
      have : V 0 = 0 := by simp [hV]
      exact h1'.trans (h0'.symm.trans this)
    · simp only [hV]
      exact Finset.sum_eq_zero fun x _ => absurd ⟨x⟩ hC
  · refine ⟨fun l => zsum ζ.length fun z => wz g ζ z * u (l.take 2 ++ (z ++ z.reverse)),
      mem_zsum_close S dl sA g hcup ζ u (by simpa [psorts] using hu), fun x y => ?_⟩
    by_cases hC : Nonempty C
    · obtain ⟨c⟩ := hC
      have h := hu' (fun _ => (c, c)) (e x y)
      simp only [reads, List.map_nil, List.append_nil] at h
      rw [← he]
      change V (e x y) = _ at h
      rw [h, Finset.sum_eq_single x (fun x' _ h => by simp [e, h]) (by simp),
        Finset.sum_eq_single y (fun y' _ h => by simp [e, h]) (by simp)]
      simp [e]
    · exact absurd ⟨x⟩ hC
  · refine zero_case fun Q => ?_
    by_cases hC : Nonempty C
    · obtain ⟨c⟩ := hC
      have h := hdeg (fun _ => (c, c)) 2 Q
      change V ((2 : K) • Q) = 2 ^ d * V Q at h
      rw [hlin] at h
      have hne : (2 : K) ^ d ≠ 2 := by
        intro h2
        have : ((2 ^ d : ℕ) : K) = ((2 : ℕ) : K) := by push_cast; exact h2
        have h3 := Nat.cast_injective this
        have : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
        omega
      have : ((2 : K) - 2 ^ d) * V Q = 0 := by rw [sub_mul, h]; ring
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd (sub_eq_zero.mp h').symm hne
      · exact h'
    · simp only [hV]
      exact Finset.sum_eq_zero fun x _ => absurd ⟨x⟩ hC

end Final

end SymPlGH.Decision.Diagram
