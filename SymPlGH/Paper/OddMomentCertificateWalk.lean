module

public import SymPlGH.Decision.Diagram.TwoMarkEffects
public import SymPlGH.Decision.Diagram.ParityAdm
public import SymPlGH.Decision.Compile.Bal.OrdPal.PalDraw

@[expose] public section

attribute [local simp] Function.swap

/-!
# The walk of Section 43.1 in typed form

Section 43.1 writes the value of every connected gadget with two terminals as a plane diagram of
the given tensors, by the walk round a spanning tree (Lemma 15.7, the expansion, read with the
legs of Section 17.6). The legs are even (`Srt.A`), odd (`Srt.X`) or reversed (`Srt.Y`); an odd leg
is glued to a reversed one and an even leg to an even one (`Srt.dl`). The typed plane diagrams of a
list of typed tensors (`TSweep`) are obtained from the number `1` and the tensors of the list by
inserting one diagram into a gap of another and by gluing two neighbouring legs of dual types.

The list of the walk (Section 43.1) is: the vector `1` and the copying tensor of an even leg, with
their adjoints; the equality of an odd, a reversed and an even leg, in each order of its legs; the
equality of two reversed legs; the edge on two odd legs; and the moments, on an even leg at an even
degree and on an odd leg at an odd one. `TList` collects what the walk uses of it.

* `tsweepPE`: typed plane diagrams are plane effects in the sense of `PlaneEffects`, with the cups of
  the three types, the edge weights `Ws` whose edge states lie in the diagrams and the spiders that
  lie in them.
* `spider_mem`: every spider on a list of even and reversed legs lies in the diagrams, with a weight
  on an even leg if the number of reversed legs is even and on an odd leg if it is odd: the legs are
  added one at a time to a cursor leg, by the equalities of three legs, the copying tensor and the
  equality of two reversed legs.
* `twoMark_mem_tsweep`: the two-mark table of every drawn graph whose edges carry the edge and whose
  inner vertices carry weights of the parity of their degrees, and whose marks have even degree,
  is a typed plane diagram with two even legs.
-/

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Diagram PlanarHom SymPlGH
open scoped BigOperators

/-- **The types of legs**: even (`A`), odd (`X`), reversed (`Y`). -/
inductive Srt
  | A
  | X
  | Y
  deriving DecidableEq

namespace Srt

/-- The type glued to a type: even to even, odd to reversed. -/
def dl : Srt → Srt
  | A => A
  | X => Y
  | Y => X

@[simp] theorem dl_dl (s : Srt) : s.dl.dl = s := by cases s <;> rfl

@[simp] theorem dl_A : A.dl = A := rfl
@[simp] theorem dl_X : X.dl = Y := rfl
@[simp] theorem dl_Y : Y.dl = X := rfl

end Srt

variable {Col : Type} [Fintype Col] [DecidableEq Col]

/-- A list of typed tensors: a list of leg types and a value on lists of colours. -/
abbrev TGiv (Col : Type) := List (List Srt × (List Col → ℂ))

/-- **Typed plane diagrams** of a list of typed tensors. -/
inductive TSweep (TG : TGiv Col) : List Srt → (List Col → ℂ) → Prop
  | one : TSweep TG [] fun _ => 1
  | given {ss : List Srt} {σ : List Col → ℂ} : (ss, σ) ∈ TG → TSweep TG ss σ
  | insert {ss ss' : List Srt} {t s : List Col → ℂ} (i : ℕ) : i ≤ ss.length → TSweep TG ss t →
      TSweep TG ss' s → TSweep TG (ss.take i ++ ss' ++ ss.drop i) fun l =>
        t (l.take i ++ l.drop (i + ss'.length)) * s ((l.drop i).take ss'.length)
  | cap {ss : List Srt} {v : List Col → ℂ} (i : ℕ) (s : Srt) : i ≤ ss.length →
      TSweep TG (ss.take i ++ s :: s.dl :: ss.drop i) v →
        TSweep TG ss fun l => ∑ c, v (l.take i ++ c :: c :: l.drop i)
  | zero (ss : List Srt) : TSweep TG ss fun _ => 0
  | add {ss : List Srt} {v w : List Col → ℂ} : TSweep TG ss v → TSweep TG ss w → TSweep TG ss (v + w)
  | smul {ss : List Srt} {v : List Col → ℂ} (c : ℂ) : TSweep TG ss v → TSweep TG ss (c • v)
  | ext {ss : List Srt} {v v' : List Col → ℂ} : TSweep TG ss v →
      (∀ l : List Col, l.length = ss.length → v l = v' l) → TSweep TG ss v'

/-- The weight-one spider, the equality of all legs. -/
abbrev eqT : List Col → ℂ := spiderEff fun _ => (1 : ℂ)

/-- **What the walk uses of the list**: the vector `1`, the copying tensor and the cup of an even
leg, the equality of an odd, a reversed and an even leg in four of its orders, and the equality of two
reversed legs. -/
structure TList (TG : TGiv Col) : Prop where
  ones : TSweep TG [.A] eqT
  copy : TSweep TG [.A, .A, .A] eqT
  cup : TSweep TG [.A, .A] eqT
  eqXYA : TSweep TG [.X, .Y, .A] eqT
  eqYXA : TSweep TG [.Y, .X, .A] eqT
  eqAYX : TSweep TG [.A, .Y, .X] eqT
  eqYAX : TSweep TG [.Y, .A, .X] eqT
  eqYY : TSweep TG [.Y, .Y] eqT

variable {TG : TGiv Col}

/-! ### List lemmas -/

@[simp] theorem take_len_add {α : Type} (L R : List α) (k : ℕ) : (L ++ R).take (L.length + k) = L ++ R.take k := by
  simp [List.take_append]

@[simp] theorem drop_len_add {α : Type} (L R : List α) (k : ℕ) : (L ++ R).drop (L.length + k) = R.drop k := by
  simp [List.drop_append]

theorem take_app_cons {α : Type} (L R : List α) (a : α) :
    (L ++ a :: R).take (L.length + 1) = L ++ [a] := by
  simp [List.take_append]

theorem drop_app_cons {α : Type} (L R : List α) (a : α) : (L ++ a :: R).drop (L.length + 1) = R := by
  simp [List.drop_append]

theorem spiderEff_append (u : Col → ℂ) (L D : List Col) :
    spiderEff u (L ++ D) = ∑ c, u c * (L.map fun x => if x = c then (1 : ℂ) else 0).prod *
      (D.map fun x => if x = c then (1 : ℂ) else 0).prod := by
  simp only [spiderEff, spiderOn, List.map_append, List.prod_append, mul_assoc]

omit [Fintype Col] in
theorem prod_ind_cons (c d : Col) (D : List Col) :
    ((c :: D).map fun x => if x = d then (1 : ℂ) else 0).prod =
      (if c = d then 1 else 0) * (D.map fun x => if x = d then (1 : ℂ) else 0).prod := by
  simp

/-- The value of two glued spiders. -/
theorem glue_val (u₁ u₂ : Col → ℂ) (L D : List Col) :
    ∑ c, spiderEff u₁ (L ++ [c]) * spiderEff u₂ (c :: D) = spiderEff (fun c => u₁ c * u₂ c) (L ++ D) := by
  simp only [spiderEff, spiderOn, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single d]
  · rw [Finset.sum_eq_single d]
    · simp only [ite_true, mul_one]; ring
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases he : e = d
    · subst he; simp [Ne.symm hb]
    · simp [he]
  · simp

/-! ### Gluing spiders -/

/-- **Gluing two spiders** along a leg and its dual: the weights multiply. -/
theorem glue {ss₁ ss₂ : List Srt} {s : Srt} {u₁ u₂ : Col → ℂ}
    (h₁ : TSweep TG (ss₁ ++ [s]) (spiderEff u₁)) (h₂ : TSweep TG (s.dl :: ss₂) (spiderEff u₂)) :
    TSweep TG (ss₁ ++ ss₂) (spiderEff fun c => u₁ c * u₂ c) := by
  have hi := TSweep.insert (ss := ss₁ ++ [s]) (ss₁ ++ [s]).length le_rfl h₁ h₂
  have hc := TSweep.cap (ss := ss₁ ++ ss₂) ss₁.length s (by simp)
    (by
      have e : (ss₁ ++ [s]).take (ss₁ ++ [s]).length ++ (s.dl :: ss₂) ++ (ss₁ ++ [s]).drop (ss₁ ++ [s]).length =
          (ss₁ ++ ss₂).take ss₁.length ++ s :: s.dl :: (ss₁ ++ ss₂).drop ss₁.length := by
        simp only [List.length_append, List.length_singleton, take_len_add, drop_len_add, List.take_left',
          List.drop_left']
        simp
      exact e ▸ hi)
  refine hc.ext fun l hl => ?_
  obtain ⟨L, D, rfl, hL⟩ : ∃ L D, l = L ++ D ∧ L.length = ss₁.length :=
    ⟨l.take ss₁.length, l.drop ss₁.length, (List.take_append_drop _ _).symm,
      by simp at hl; simp; omega⟩
  have hD : D.length = ss₂.length := by simp at hl; omega
  rw [← glue_val]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [List.length_append, List.length_cons, List.length_nil, ← hL, ← hD,
    List.take_left', List.drop_left', Nat.add_assoc, take_len_add, drop_len_add]
  have hz : List.drop (1 + (D.length + 1)) (c :: c :: D) = [] := List.drop_eq_nil_of_le (by simp)
  simp [hz]

theorem eqT_ext (u v : Col → ℂ) (h : ∀ c, u c = v c) : spiderEff u = spiderEff v := by
  have : u = v := funext h
  rw [this]

theorem eqT_pair (a b : Col) : (eqT [a, b] : ℂ) = if a = b then 1 else 0 := by
  simp only [eqT, spiderEff, spiderOn, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    one_mul]
  by_cases h : a = b
  · subst h; simp
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases ha : a = c
    · subst ha; simp [Ne.symm h]
    · simp [ha]

theorem eqT_one (a : Col) : (eqT [a] : ℂ) = 1 := by
  simp [eqT, spiderEff, spiderOn]

theorem spiderEff_one (u : Col → ℂ) (a : Col) : spiderEff u [a] = u a := by
  simp [spiderEff, spiderOn]

theorem glue1 {ss₁ ss₂ : List Srt} {s : Srt} {u : Col → ℂ}
    (h₁ : TSweep TG (ss₁ ++ [s]) (spiderEff u)) (h₂ : TSweep TG (s.dl :: ss₂) eqT) :
    TSweep TG (ss₁ ++ ss₂) (spiderEff u) := by
  have h := glue h₁ h₂
  rwa [eqT_ext (fun c => u c * 1) u (fun c => mul_one _)] at h

/-! ### The cups and the pieces of the cursor -/

/-- **The cups of the three types**: the equality of a leg and its dual. -/
theorem cup_mem (hT : TList TG) (s : Srt) : TSweep TG [s, s.dl] eqT := by
  cases s
  · exact hT.cup
  · exact glue1 (ss₁ := [.X, .Y]) (s := .A) (ss₂ := []) hT.eqXYA hT.ones
  · exact glue1 (ss₁ := [.Y, .X]) (s := .A) (ss₂ := []) hT.eqYXA hT.ones

/-- The equality of two reversed legs and an even one. -/
theorem eqYYA (hT : TList TG) : TSweep TG [.Y, .Y, .A] eqT :=
  glue1 (ss₁ := [.Y]) (s := .Y) (ss₂ := [.Y, .A]) hT.eqYY hT.eqXYA

/-- The type of the cursor after a leg: a reversed leg exchanges an even and an odd cursor. -/
def flp (s : Srt) : Srt := if s = .A then .X else .A

/-- The next cursor. -/
def nextCur (cur x : Srt) : Srt := if x = .Y then flp cur else cur

theorem piece (hT : TList TG) (cur x : Srt) (hc : cur = .A ∨ cur = .X) (hx : x = .A ∨ x = .Y) :
    TSweep TG (cur.dl :: [x, nextCur cur x]) eqT := by
  rcases hc with rfl | rfl <;> rcases hx with rfl | rfl
  · exact hT.copy
  · exact hT.eqAYX
  · exact hT.eqYAX
  · exact eqYYA hT

theorem nextCur_mem (cur x : Srt) (hc : cur = .A ∨ cur = .X) : nextCur cur x = .A ∨ nextCur cur x = .X := by
  unfold nextCur flp
  rcases hc with rfl | rfl <;> by_cases hx : x = .Y <;> simp [hx]

theorem foldl_nextCur_mem : ∀ (ss : List Srt) (cur : Srt), (cur = .A ∨ cur = .X) →
    ss.foldl nextCur cur = .A ∨ ss.foldl nextCur cur = .X
  | [], _, h => h
  | x :: ss, cur, h => foldl_nextCur_mem ss (nextCur cur x) (nextCur_mem cur x h)

theorem foldl_nextCur : ∀ (ss : List Srt) (cur : Srt), (cur = .A ∨ cur = .X) →
    ss.foldl nextCur cur = if ss.count .Y % 2 = 0 then cur else flp cur
  | [], _, _ => by simp
  | x :: ss, cur, h => by
    rw [List.foldl_cons, foldl_nextCur ss (nextCur cur x) (nextCur_mem cur x h), List.count_cons]
    unfold nextCur
    by_cases hx : x = .Y
    · subst hx
      have hf : flp (flp cur) = cur := by rcases h with rfl | rfl <;> rfl
      simp only [ite_true, beq_self_eq_true]
      rcases Nat.mod_two_eq_zero_or_one (ss.count .Y) with h2 | h2
      · have : (ss.count .Y + 1) % 2 = 1 := by omega
        simp [h2, this]
      · have : (ss.count .Y + 1) % 2 = 0 := by omega
        simp [h2, this, hf]
    · have : (x == Srt.Y) = false := by simpa using hx
      simp [hx, this]

/-- **The cursor construction**: the legs of `ss` added one at a time to a cursor leg carrying the
weight. -/
theorem cursor (hT : TList TG) (u : Col → ℂ) : ∀ (ss : List Srt), (∀ x ∈ ss, x = .A ∨ x = .Y) →
    ∀ cur, (cur = .A ∨ cur = .X) → TSweep TG [cur] (spiderEff u) →
      TSweep TG (ss ++ [ss.foldl nextCur cur]) (spiderEff u) := by
  intro ss
  induction ss using List.reverseRecOn with
  | nil => intro _ cur _ h; simpa using h
  | append_singleton pre x ih =>
    intro hss cur hc h
    have hpre := ih (fun y hy => hss y (List.mem_append_left _ hy)) cur hc h
    have hx := hss x (by simp)
    have hm := foldl_nextCur_mem pre cur hc
    have hg := glue1 hpre (piece hT (pre.foldl nextCur cur) x hm hx)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    simpa using hg

/-- **Spiders on even and reversed legs**: with a weight on an even leg when the number of reversed
legs is even, and on an odd leg when it is odd. -/
theorem spider_mem (hT : TList TG) (ss : List Srt) (hss : ∀ x ∈ ss, x = .A ∨ x = .Y) (u : Col → ℂ)
    (hu : TSweep TG [if ss.count .Y % 2 = 0 then .A else .X] (spiderEff u)) : TSweep TG ss (spiderEff u) := by
  have hc : (if ss.count .Y % 2 = 0 then Srt.A else .X) = .A ∨ (if ss.count .Y % 2 = 0 then Srt.A else .X) = .X := by
    split_ifs <;> simp
  have h := cursor hT u ss hss _ hc hu
  rw [foldl_nextCur ss _ hc] at h
  have hA : (if ss.count .Y % 2 = 0 then (if ss.count .Y % 2 = 0 then Srt.A else .X)
      else flp (if ss.count .Y % 2 = 0 then Srt.A else .X)) = .A := by
    split_ifs <;> rfl
  rw [hA] at h
  simpa using glue1 (ss₂ := []) h hT.ones

/-! ### Rotation and caps with an edge weight -/

/-- **Rotation of the boundary** by the cup of the first leg. -/
theorem rot_mem (hT : TList TG) {s : Srt} {ss : List Srt} {t : List Col → ℂ} (h : TSweep TG (s :: ss) t) :
    TSweep TG (ss ++ [s]) fun l => t (l.rotate ss.length) := by
  have hc := cup_mem hT s.dl
  rw [Srt.dl_dl] at hc
  have hi := TSweep.insert 1 (by simp) hc h
  have hcap := TSweep.cap (ss := ss ++ [s]) 0 s.dl (Nat.zero_le _)
    (by
      have e : [s.dl, s].take 1 ++ (s :: ss) ++ [s.dl, s].drop 1 =
          (ss ++ [s]).take 0 ++ s.dl :: s.dl.dl :: (ss ++ [s]).drop 0 := by simp
      exact e ▸ hi)
  refine hcap.ext fun l hl => ?_
  rcases List.eq_nil_or_concat l with rfl | ⟨L, b, rfl⟩
  · simp at hl
  · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hl ⊢
    have hL : L.length = ss.length := by omega
    simp only [List.take_zero, List.drop_zero, List.nil_append, List.length_cons]
    simp only [← hL]
    rw [List.rotate_append_length_eq]
    have e1 : ∀ c : Col, List.drop (1 + (L.length + 1)) (c :: c :: (L ++ [b])) = [b] := fun c => by
      rw [show 1 + (L.length + 1) = L.length + 2 by omega]; simp
    have e2 : ∀ c : Col, List.take (L.length + 1) (List.drop 1 (c :: c :: (L ++ [b]))) = c :: L := fun c => by
      simp
    simp only [e1, e2, List.take_succ_cons, List.take_zero]
    rw [Finset.sum_eq_single b]
    · simp [eqT_pair]
    · intro c _ hc; simp [eqT_pair, hc]
    · simp

/-- The value of an edge weight on two colours. -/
def pairW (ω : Matrix Col Col ℂ) : List Col → ℂ
  | [a, b] => ω a b
  | _ => 0

variable (TG) in
/-- **The edge weights** on two neighbouring legs of types `s, s'`: those whose edge state on the dual
legs, `[s'.dl, s.dl]`, is a typed plane diagram. -/
def Ws (s s' : Srt) : Set (Matrix Col Col ℂ) := {ω | TSweep TG [s'.dl, s.dl] (pairW ω.transpose)}

variable (TG) in
/-- **The admissible spiders**: those that are typed plane diagrams. -/
def Adm (ss : List Srt) (u : Col → ℂ) : Prop := TSweep TG ss (spiderOn Finset.univ u)

omit [DecidableEq Col] in
/-- **A cap with an edge weight**: the weight is inserted after the two legs and glued to them. -/
theorem capW {L₁ R : List Srt} {s s' : Srt} {t : List Col → ℂ} {ω : Matrix Col Col ℂ}
    (h : TSweep TG (L₁ ++ s :: s' :: R) t) (hω : ω ∈ Ws TG s s') :
    TSweep TG (L₁ ++ R) fun l => ∑ a, ∑ b, ω a b * t (l.take L₁.length ++ a :: b :: l.drop L₁.length) := by
  have hi := TSweep.insert (L₁.length + 2) (by simp) h hω
  have hc1 := TSweep.cap (ss := L₁ ++ s :: s.dl :: R) (L₁.length + 1) s' (by simp)
    (by
      have e : (L₁ ++ s :: s' :: R).take (L₁.length + 2) ++ [s'.dl, s.dl] ++ (L₁ ++ s :: s' :: R).drop (L₁.length + 2) =
          (L₁ ++ s :: s.dl :: R).take (L₁.length + 1) ++ s' :: s'.dl :: (L₁ ++ s :: s.dl :: R).drop (L₁.length + 1) := by
        simp
      exact e ▸ hi)
  have hc2 := TSweep.cap (ss := L₁ ++ R) L₁.length s (by simp)
    (by
      have e : L₁ ++ s :: s.dl :: R = (L₁ ++ R).take L₁.length ++ s :: s.dl :: (L₁ ++ R).drop L₁.length := by simp
      exact e ▸ hc1)
  refine hc2.ext fun l hl => ?_
  obtain ⟨L, D, rfl, hL⟩ : ∃ L D, l = L ++ D ∧ L.length = L₁.length :=
    ⟨l.take L₁.length, l.drop L₁.length, (List.take_append_drop _ _).symm, by simp at hl; simp; omega⟩
  simp only [← hL, List.take_left', List.drop_left', List.length_cons, List.length_nil]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  have e1 : (L ++ a :: a :: D).take (L.length + 1) = L ++ [a] := take_app_cons L _ a
  have e2 : (L ++ a :: a :: D).drop (L.length + 1) = a :: D := drop_app_cons L _ a
  rw [e1, e2]
  have e3 : L ++ [a] ++ c :: c :: a :: D = L ++ (a :: c :: c :: a :: D) := by simp
  rw [e3]
  have e4 : L.length + 2 + (0 + 1 + 1) = L.length + 4 := by omega
  simp only [e4, take_len_add, drop_len_add, Nat.add_assoc]
  simp [pairW, mul_comm]

/-! ### Typed plane diagrams are plane effects -/

/-- **The plane effects of typed plane diagrams.** -/
def tsweepPE (hT : TList TG) : UPlaneEffects Srt Col ℂ (Ws TG) (Adm TG) where
  mem := TSweep TG
  ext ss t t' h hT' := h.ext fun l hl => hT' l ((colList_univ _ _).mpr hl)
  zero ss := TSweep.zero ss
  unit := TSweep.one
  insert ss ss' t s i hi ht hs := TSweep.insert i hi ht hs
  rot s ss t h := rot_mem hT h
  cap ss t s s' ω hω i hi h := by
    have h' := capW (L₁ := ss.take i) (R := ss.drop i) h hω
    rw [List.take_append_drop] at h'
    have hl : (ss.take i).length = i := by simp; omega
    rw [hl] at h'
    exact h'
  spider ss u h := h

/-! ### The walk -/

/-- The leg types of the ports of the apex network: reversed at the ends of the edges of the graph,
even at the apex edges. -/
def srtW {E0 : Type} (p : Port E0) : Srt := if srtP p then .Y else .A

theorem count_srtW {E0 : Type} : ∀ w : List (Port E0), (psorts srtW w).count .Y = (psorts srtP w).count true
  | [] => rfl
  | p :: w => by
    have ih := count_srtW w
    simp only [psorts] at ih ⊢
    simp only [List.map_cons, List.count_cons, ih]
    unfold srtW
    cases srtP p <;> simp

theorem pairD_one_eq (a b : Col) : pairD (fun _ : Col => (1 : ℂ)) [a, b] = eqT [a, b] := by
  rw [eqT_pair]; rfl

/-- **The walk of Section 43.1 in typed form**: the two-mark table of every drawn graph whose edges
carry the edge `W` (a symmetric matrix whose state on two odd legs is a typed plane diagram), whose
inner vertices carry weights of the parity of their degrees, on an even leg at an even degree and on
an odd leg at an odd one, and whose marks have even degree, is a typed plane diagram on two even
legs. -/
theorem twoMark_mem_tsweep (hT : TList TG) (W : Matrix Col Col ℂ) (hWs : W.transpose = W)
    (hedge : TSweep TG [.X, .X] (pairW W))
    {V E0 : Type} [Fintype V] [Fintype E0] [DecidableEq E0] (G : MultiGraph (Fin 2 ⊕ V) E0)
    (D : OrderedBoundaryDrawing G) (wt : V → Col → ℂ)
    (hwt : ∀ v, TSweep TG [if portDeg G (.inr v) % 2 = 0 then .A else .X] (spiderEff (wt v)))
    (hmark : ∀ i, portDeg G (.inl i) % 2 = 0) :
    ∃ t, TSweep TG [.A, .A] t ∧ ∀ x y, t [x, y] = SymPlGH.Decision.Negative.gval G W wt ![x, y] := by
  have hcup2 : ∀ s : Srt, TSweep TG [s, s.dl] (pairD fun _ => 1) := fun s =>
    (cup_mem hT s).ext fun l hl => by
      match l, hl with
      | [a, b], _ => exact (pairD_one_eq a b).symm
  refine twoMark_mem_planeEffects (S := tsweepPE hT) (dl := Srt.dl) (sA := .A) (g := fun _ _ => 1)
    (g' := fun _ _ => 1) G D W wt srtW rfl (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => one_mul _) ?_
  · intro e
    show TSweep TG [Srt.X, Srt.X] (pairW W.transpose)
    rw [hWs]; exact hedge
  · intro e
    show TSweep TG [Srt.X, Srt.X] (pairW W.transpose.transpose)
    rw [Matrix.transpose_transpose]; exact hedge
  · intro i b
    show TSweep TG [Srt.A, Srt.A] (pairW (1 : Matrix Col Col ℂ).transpose)
    refine hT.cup.ext fun l hl => ?_
    match l, hl with
    | [a, b], _ =>
      rw [eqT_pair]
      by_cases h : a = b
      · subst h; simp [pairW]
      · simp [pairW, Matrix.one_apply, h, Ne.symm h]
  · exact hcup2 .A
  · exact hcup2
  · intro s
    show TSweep TG [s.dl.dl, s.dl] (pairW (Matrix.diagonal fun _ => (1 : ℂ)).transpose)
    rw [Srt.dl_dl]
    refine (cup_mem hT s).ext fun l hl => ?_
    match l, hl with
    | [a, b], _ =>
      rw [eqT_pair]
      by_cases h : a = b
      · subst h; simp [pairW]
      · simp [pairW, Matrix.diagonal_apply, h, Ne.symm h]
  · intro u w hnd hrow
    have hss : ∀ x ∈ psorts srtW w, x = .A ∨ x = .Y := by
      intro x hx
      simp only [psorts, List.mem_map] at hx
      obtain ⟨p, -, rfl⟩ := hx
      unfold srtW; split_ifs <;> simp
    have hc : (psorts srtW w).count .Y = portDeg G u := by
      rw [count_srtW]; exact count_psorts_row G u w hnd hrow
    refine spider_mem hT _ hss _ ?_
    rw [hc]
    rcases u with i | v
    · rw [hmark i]
      exact hT.ones.ext fun l hl => by rfl
    · exact hwt v

end SymPlGH.Paper.OddMomentCertificate
