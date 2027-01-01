module

public import SymPlGH.Paper.Section14PlusWrapPieces

/-!
# The pieces of the entries of Rule 3 of the fold (proof of Lemma 14.36)

A disc obtained by (C3) is a given entry of the list of the fold, whose pieces are those of Rule 3 (Lemma 14.52, in
the proof of Lemma 14.36):

* the disc of a bend: `R_{Δ,ω} = Inv`, the one piece naming no member (`plusC3BendPieces`);
* a pairing of two adjacent parts of the front: `R_{Δ,ω} = R_{Δ',ω}`, the one piece naming the set `R` of the disc
  inside at the same station (`plusC3PairPieces`);
* a wire of the port bent into the front: `R_{Δ,ω}` is the union, over the names `x` of the bent letter, of the
  intersections of `{the name of the letter is x}` (the label key of the name, at the code of `x`) with
  `R_{Δ',ω''(x)}` (`plusC3FrontPieces`).

At the layout every member of every piece is earlier than the set `R` of the entry (`plusC3BendPieces_bounds`,
`plusC3PairPieces_bounds`, `plusC3FrontPieces_bounds`), and the set of the entry is the union of its pieces
(`plusC3BendPieces_iff`, `plusC3PairPieces_iff`, `plusC3FrontPieces_iff`): these are the two halves of the fact that a
given entry of the fold lists its set.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Summation

attribute [local instance] Classical.propDecidable

section Layout

variable {Context : Type} (Ly : PlusFoldLayout Context) {d r : ℕ} {arity : Context → ℕ}
  {dom : (x : Context) → (Fin (arity x) → Fin d) → Prop}
  {labMap : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r}
  {clsSet : (x : Context) → Ly.ClsKey → (Fin (arity x) → Fin d) → Prop}
  {discSet : (x : Context) → Ly.DiscKey → (Fin (arity x) → Fin d) → Prop}
  {dirMap : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r}

/-- **The pieces of the disc of a bend** (Lemma 14.52): the one piece naming no member, so that the set is `Inv`. -/
def plusC3BendPieces : List FramePiece := [([], [])]

/-- **The pieces of a pairing** (Lemma 14.52): the one piece naming the set `R` of the key number `t'`, the disc inside
at the same station. -/
def plusC3PairPieces (x : Context) (t' : ℕ) : List FramePiece := [([], [Ly.discIdx r x t'])]

/-- **The pieces of a wire of the port bent into the front** (Lemma 14.52): for every name `a` of the bent letter, the
member `{name = a}` at the label key number `iN` at the code `codeN a`, and the set `R` of the key number `pR a`, the
disc inside at the image of the station under the matching of the letter at the number named `a`. -/
def plusC3FrontPieces {Nm : Type} [Fintype Nm] (x : Context) (iN : ℕ) (codeN : Nm → Fin r) (pR : Nm → ℕ) :
    List FramePiece :=
  rule3BendFrontPieces (fun a => Ly.labIdx r x iN (codeN a)) (fun a => Ly.discIdx r x (pR a))

theorem plusC3BendPieces_bounds (x : Context) (t : ℕ) :
    ∀ pc ∈ plusC3BendPieces, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r) (Ly.discBase r x) t := by
  intro pc hpc
  simp only [plusC3BendPieces, List.mem_singleton] at hpc
  subst hpc
  exact ⟨rfl, fun j hj => by simp at hj⟩

/-- **The member of the piece of a pairing is earlier**: the disc inside precedes the entry. -/
theorem plusC3PairPieces_bounds (hdir : Ly.nDir = r) (x : Context) {t t' : ℕ} (ht : t' < t) :
    ∀ pc ∈ plusC3PairPieces Ly (r := r) x t', pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r) (Ly.discBase r x) t := by
  intro pc hpc
  simp only [plusC3PairPieces, List.mem_singleton] at hpc
  subst hpc
  refine ⟨rfl, fun j hj => ?_⟩
  simp only [List.mem_singleton] at hj
  subst hj
  have hm : (t' + 1) * (r + 1) ≤ t * (r + 1) := Nat.mul_le_mul_right _ ht
  simp only [PlusFoldLayout.discIdx, plusDiscIdx, hdir]
  rw [Nat.add_mul] at hm
  omega

/-- **The members of the pieces of a bend into the front are earlier**: the key of the name is a label key, and the
discs inside precede the entry. -/
theorem plusC3FrontPieces_bounds {Nm : Type} [Fintype Nm] (hdir : Ly.nDir = r) (x : Context) (iN : ℕ)
    (hiN : iN < (Ly.labKeys x).length) (codeN : Nm → Fin r) (pR : Nm → ℕ) (t : ℕ) (hR : ∀ a, pR a < t) :
    ∀ pc ∈ plusC3FrontPieces Ly x iN codeN pR, pc.1 = [] ∧
      ∀ j ∈ pc.2, j < plusDiscIdx (r := r) (Ly.discBase r x) t := by
  intro pc hpc
  obtain ⟨a, -, rfl⟩ := mem_unionPieces.mp hpc
  refine ⟨rfl, fun j hj => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · have hv := (codeN a).isLt
    have hm : (iN + 1) * r ≤ (Ly.labKeys x).length * r := Nat.mul_le_mul_right _ hiN
    simp only [PlusFoldLayout.labIdx, PlusFoldLayout.discBase, PlusFoldLayout.clsBase, plusDiscIdx, Nat.mul_zero,
      Nat.zero_add]
    rw [Nat.add_mul] at hm
    omega
  · have hm : (pR a + 1) * (r + 1) ≤ t * (r + 1) := Nat.mul_le_mul_right _ (hR a)
    simp only [PlusFoldLayout.discIdx, plusDiscIdx, hdir]
    rw [Nat.add_mul] at hm
    omega

variable {K : Type} [Field K] {N : Type} [AddCommGroup N] [Module K N]

/-- **The set of the disc of a bend is the union of its pieces** (Lemma 14.52): its value does not vanish on the
domain. -/
theorem plusC3BendPieces_iff (x : Context) (V : (Fin (arity x) → Fin d) → N) (hκ : ∀ z, dom x z → V z ≠ 0)
    (z : Fin (arity x) → Fin d) :
    (dom x z ∧ V z ≠ 0) ↔
      dom x z ∧ ∃ pc ∈ plusC3BendPieces, ∀ j ∈ pc.2, Ly.layoutRel r dom labMap clsSet discSet dirMap x j z := by
  simp only [plusC3BendPieces, List.mem_singleton, exists_eq_left, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨fun h => h.1, fun h => ⟨h, hκ z h⟩⟩

/-- **The set of a pairing is the union of its pieces** (Lemma 14.52): its value is a nonzero multiple of that of
the disc inside at the same station. -/
theorem plusC3PairPieces_iff (x : Context) (t' : ℕ) (V V' : (Fin (arity x) → Fin d) → N)
    (hval : ∀ z, dom x z → ∃ c : K, c ≠ 0 ∧ V z = c • V' z)
    (hdisc : ∀ z, Ly.layoutRel r dom labMap clsSet discSet dirMap x (Ly.discIdx r x t') z ↔ dom x z ∧ V' z ≠ 0)
    (z : Fin (arity x) → Fin d) :
    (dom x z ∧ V z ≠ 0) ↔
      dom x z ∧ ∃ pc ∈ plusC3PairPieces Ly (r := r) x t', ∀ j ∈ pc.2, Ly.layoutRel r dom labMap clsSet discSet dirMap x j z := by
  simp only [plusC3PairPieces, List.mem_singleton, exists_eq_left, forall_eq, hdisc z]
  constructor
  · rintro ⟨hz, hv⟩
    obtain ⟨c, -, e⟩ := hval z hz
    exact ⟨hz, hz, fun h0 => hv (by rw [e, h0, smul_zero])⟩
  · rintro ⟨hz, -, hv⟩
    obtain ⟨c, hc, e⟩ := hval z hz
    exact ⟨hz, by rw [e]; exact smul_ne_zero hc hv⟩

/-- **The set of a bend into the front is the union of its pieces** (Lemma 14.52): the label key number `iN` reads
the code of the name of the bent letter, the codes of distinct names differ, and the value is a nonzero multiple of
that of the disc inside at the key number `pR a` for the name `a` of the letter. -/
theorem plusC3FrontPieces_iff {Nm : Type} [Fintype Nm] (hr : 0 < r) (x : Context) (iN : ℕ)
    (hiN : iN < (Ly.labKeys x).length) (codeN : Nm → Fin r) (hcode : Function.Injective codeN) (pR : Nm → ℕ)
    (name : (Fin (arity x) → Fin d) → Nm) (V : (Fin (arity x) → Fin d) → N) (V' : Nm → (Fin (arity x) → Fin d) → N)
    (hname : ∀ z, dom x z → labMap x (Ly.labCode (Ly.labKeys x)[iN]) z = codeN (name z))
    (hval : ∀ z, dom x z → ∃ c : K, c ≠ 0 ∧ V z = c • V' (name z) z)
    (hdisc : ∀ a z, Ly.layoutRel r dom labMap clsSet discSet dirMap x (Ly.discIdx r x (pR a)) z ↔
      dom x z ∧ V' a z ≠ 0)
    (z : Fin (arity x) → Fin d) :
    (dom x z ∧ V z ≠ 0) ↔
      dom x z ∧ ∃ pc ∈ plusC3FrontPieces Ly x iN codeN pR,
        ∀ j ∈ pc.2, Ly.layoutRel r dom labMap clsSet discSet dirMap x j z := by
  rw [plusC3FrontPieces, rule3BendFrontPieces, unionPieces_iff]
  have hlab : ∀ a, Ly.layoutRel r dom labMap clsSet discSet dirMap x (Ly.labIdx r x iN (codeN a)) z ↔
      dom x z ∧ name z = a := by
    intro a
    rw [plusWrapPieces_rel_ao Ly r hr x hiN]
    refine ⟨fun ⟨hz, h⟩ => ⟨hz, hcode ((hname z hz).symm.trans h)⟩, fun ⟨hz, h⟩ => ⟨hz, ?_⟩⟩
    rw [hname z hz, h]
  constructor
  · rintro ⟨hz, hv⟩
    obtain ⟨c, -, e⟩ := hval z hz
    refine ⟨hz, name z, trivial, fun j hj => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact (hlab _).mpr ⟨hz, rfl⟩
    · exact (hdisc _ z).mpr ⟨hz, fun h0 => hv (by rw [e, h0, smul_zero])⟩
  · rintro ⟨hz, a, -, h⟩
    have ha := ((hlab a).mp (h _ (by simp))).2
    have hv := ((hdisc a z).mp (h _ (by simp))).2
    obtain ⟨c, hc, e⟩ := hval z hz
    refine ⟨hz, ?_⟩
    rw [e, ha]
    exact smul_ne_zero hc hv

end Layout

end SymPlGH.Paper.Section14Record
