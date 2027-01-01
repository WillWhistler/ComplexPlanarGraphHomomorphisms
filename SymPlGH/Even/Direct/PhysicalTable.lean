module

public import SymPlGH.Even.Direct.State
public import SymPlGH.Even.Direct.White.WhiteBigonLocal

/-!
# The physical coupons of the replay drawing and the flat white-bigon identity

See Section 14. The physical part of a state (Theorem 14.1) is drawn with three
coupons of the fixed table:

* `copy`: the coordinate COPY of a strand, of any arity (Theorem 14.1), the entry `1` exactly when
  all legs carry the same colour;
* `cornerP`, `cornerQ`: the corner leaves `j_L(e_x) = P_x` and `j_R(e_y) = Q_y` of a host
  product, each with three ports `[leg, host in, host out]`, the entry at colour `i` and host
  indices `(a, b)` being the matrix entry `(P_i)_{ab}`, resp. `(Q_j)_{ab}`.

The host product of a black face is the cycle of its corner coupons joined by host ribbons;
its contraction is the trace of the product (Section 14). `PhysicalTable` asks only that the
corners are of rank one and that `Tr(P_i Q_j)` is a constant `T` (`q⁻¹` for the checkerboard
corners, `PhysicalTable.ofHadamard`).

`whiteBigon_region` is Theorem 14.10 on the flat drawing after the clearing Theorem 14.10: the two
host cycles through `P_x Q_y` (in `F₁`) and `Q_y P_x` (in `F₂`), with the COPY trees of `x`
and `y`, contract to `T` times one cycle through `P_x … Q_y …` with one leg fewer at each
COPY. With `macroDenote_replace` it gives `coreValue` at tag 3 for a bare white bigon.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- All entries of a list are equal (the support of a COPY coupon). -/
def AllEqual (l : List ℕ) : Prop := ∀ a ∈ l, ∀ b ∈ l, a = b

instance (l : List ℕ) : Decidable (AllEqual l) := by
  unfold AllEqual
  infer_instance

/-- Being constant is invariant under permutations. -/
theorem AllEqual.perm_iff {l l' : List ℕ} (p : l.Perm l') : AllEqual l ↔ AllEqual l' := by
  unfold AllEqual
  simp only [p.mem_iff]

/-- A list headed by `i` is constant exactly when `i = j` and the rest is constant. -/
theorem allEqual_cons_of_mem {i j : ℕ} {l : List ℕ} (mem : j ∈ l) : AllEqual (i :: l) ↔ i = j ∧ AllEqual l := by
  constructor
  · intro all
    exact ⟨all i List.mem_cons_self j (List.mem_cons_of_mem i mem),
      fun a ha b hb => all a (List.mem_cons_of_mem i ha) b (List.mem_cons_of_mem i hb)⟩
  · rintro ⟨rfl,all⟩ a ha b hb
    have ha' : a ∈ l := by
      rcases List.mem_cons.mp ha with h | h
      · rw [h]; exact mem
      · exact h
    have hb' : b ∈ l := by
      rcases List.mem_cons.mp hb with h | h
      · rw [h]; exact mem
      · exact h
    exact all a ha' b hb'

/-- The fixed labels of the physical part: the letters of the two strands `A_L`, `A_R` and
of the host index, and the coupons COPY, `P` and `Q` (Theorem 14.1). -/
structure PhysicalLabels where
  strandL : ℕ
  strandR : ℕ
  host : ℕ
  copy : ℕ
  cornerP : ℕ
  cornerQ : ℕ

/-- The table at the physical coupons: COPY, and two corners of rank one,
`(P_i)_{ab} = v_i(a) w_i(b)` and `(Q_j)_{ab} = s_j(a) t_j(b)`, with constant trace
`Tr(P_i Q_j) = T` (Theorem 14.1 and Lemma 14.4). -/
structure PhysicalTable {K : Type} [CommRing K] (A : Alphabet K) (L : PhysicalLabels) (T : K) where
  v : ℕ → ℕ → K
  w : ℕ → ℕ → K
  s : ℕ → ℕ → K
  t : ℕ → ℕ → K
  copy : ∀ W l, A.coupon L.copy [] W l [] = if AllEqual l then 1 else 0
  cornerP : ∀ W i a b, A.coupon L.cornerP [] W [i,a,b] [] = v i a * w i b
  cornerQ : ∀ W j a b, A.coupon L.cornerQ [] W [j,a,b] [] = s j a * t j b
  trace : ∀ i j, i < A.dim L.strandL → j < A.dim L.strandR →
    (∑ m : Fin (A.dim L.host), w i m * s j m) * (∑ m : Fin (A.dim L.host), t j m * v i m) = T

/-- A COPY node on the listed leg ribbons. -/
def copyNode (L : PhysicalLabels) (legs : List ℕ) : MacroVertex := (.inl L.copy,legs.map (·,false))

/-- A corner node `[leg, host in, host out]`. -/
def cornerNode (label leg hostIn hostOut : ℕ) : MacroVertex :=
  (.inl label,[(leg,false),(hostIn,false),(hostOut,false)])

section Tensors

variable {K : Type} [CommRing K] {A : Alphabet K} {L : PhysicalLabels} {T : K} (table : PhysicalTable A L T)
  (ws : WordProgram) (word : ℕ → Word)

/-- The colours of unflipped legs are the colours of the legs. -/
theorem flatMap_portColour_false (c : ℕ → List ℕ) (legs : List ℕ) :
    (legs.map (·,false)).flatMap (portColour c) = legs.flatMap c := by
  induction legs with
  | nil => rfl
  | cons e legs ih =>
      simp only [List.map_cons,List.flatMap_cons,ih]
      rfl

include table in
/-- The tensor of a copy node is one when its legs carry equal colours and zero otherwise. -/
theorem vertexTensor_copyNode (c : ℕ → List ℕ) (legs : List ℕ) :
    vertexTensor A ws word c (copyNode L legs) = if AllEqual (legs.flatMap c) then 1 else 0 := by
  unfold vertexTensor copyNode
  simp only
  rw [table.copy,flatMap_portColour_false]

end Tensors

section Sums

variable {K : Type} [CommRing K] (dim : ℕ → ℕ) (word : ℕ → Word)

/-- Summing a ribbon of one letter. -/
theorem sumCol_cons_single (e x : ℕ) (single : word e = [(x,false)]) (es : List ℕ) (f : (ℕ → List ℕ) → K)
    (c : ℕ → List ℕ) :
    sumCol dim word (e :: es) f c = ∑ i : Fin (dim x), sumCol dim word es f (Function.update c e [i.val]) := by
  simp only [sumCol,single,sumOver]

/-- A valid assignment of a one-letter ribbon is one colour below the dimension. -/
theorem valid_single {x : ℕ} {l : List ℕ} (valid : Valid dim [(x,false)] l) : ∃ i, l = [i] ∧ i < dim x := by
  rcases valid with _ | ⟨hi,_ | _⟩
  exact ⟨_,rfl,hi⟩

end Sums

/-- Updating the colouring of a ribbon outside the legs does not change their colours. -/
theorem flatMap_update_away (c : ℕ → List ℕ) (e : ℕ) (l : List ℕ) (legs : List ℕ) (away : e ∉ legs) :
    legs.flatMap (Function.update c e l) = legs.flatMap c :=
  List.flatMap_congr fun e' member => Function.update_of_ne (fun h => away (by rw [← h]; exact member)) _ _

end SymPlGH.Record.Direct
