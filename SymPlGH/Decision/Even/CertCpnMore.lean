module

public import SymPlGH.Decision.Even.CertCpnIds
public import SymPlGH.Decision.Even.CertEntMore
public import SymPlGH.Even.Direct.Seed.SeedEntrance

@[expose] public section

attribute [local simp] Function.swap

/-!
# The junction, vertex and edge coupons of an even certificate in normal form

Theorem 42.1, test 1 (for each grade the binary split takes `v_C^{r+t}` to `v_C^r ⊗ v_C^t`; for `0 ≤ m < N` the
decoder fed by the indicated cup and field gives `Σ_x β_x^m f(x) v^{-m}_{C(x)} ⊗ e_x`; the encoded old coupon
matrices are checked as initial old maps), Section 42 (the normal form `J(ω_B ⊗ ω_A)` with `J` natural for both
physical wires) and Lemmas 14.13 and 14.20.

The fourth further identity of a shape carries the number of its **coupon roles** (`CpnRoles`): for each shore
the junctions of the grades `1 ≤ j ≤ N` and the vertex coupons of the normalized states (indexed like the field
pairs of the shore in the cyclic datum), and the edge coupon. Every coupon is a state on its port word stored as a
column, with its normal form `Σ_ν J_ν (ω_{B,ν} ⊗ ω_{A,ν})` (`NFCoupon`). The port words are those read by the
entrance: `W_j ++ W̄_1 ++ W̄_{p(j)}` for the junction of grade `j` (`p` the predecessor grade), `W̄_g ++ Z̄` for the
vertex coupon of grade `g` with the input word `Z` of its decoder, and `W_R ++ W_L` (the strings of grade one)
for the edge coupon. The identities (`cpnIds`) are the naturality squares of every `J_ν` for both strands, the
normal-form sums, the junction values, the vertex values with an invertible vertex constant, and they are the
further identities `cpnOf`; their laws are `CpnLaws` (`cpnLaws_of`, `cpnLaws_of_extra`). The well-formedness check
`cpnOK` also asks that the grade modulus `d.2.1` of the cyclic datum divide `2N` (`CpnLaws.modDvd`): the half-degrees
are read modulo `N = h`, and `2j` is to agree with the degree modulo `h`, so also modulo `d_s`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Record.Direct Finset
open SymPlGH.Decision.Arithmetic (sortedWeight)

/-- A coupon in normal form: `(port word, column slot, terms J (ω_B ⊗ ω_A))`. -/
abbrev NFCoupon := List (ℕ × Bool) × ℕ × List NFTerm

/-- A vertex coupon: `(coupon, decoder index, grade, constant slot, inverse slot, field pair)`; the vertex coupons
of a shore are indexed by a field pair of the cyclic datum and a grade, as the normalized states of Lemma 14.20. -/
abbrev VnRole := NFCoupon × ℕ × ℕ × ℕ × ℕ × ℕ

/-- **The coupon roles**: `((junctions of L, of R), (vertex coupons of L, of R), edge coupon)`; the junction of
grade `j` is the entry `j - 1`. -/
abbrev CpnRoles := (List NFCoupon × List NFCoupon) × (List VnRole × List VnRole) × NFCoupon

namespace CpnRoles
variable (C : CpnRoles)
/-- The junction coupons of a shore. -/
def jns (sh : Bool) : List NFCoupon := if sh then C.1.2 else C.1.1
/-- The `j`-th junction coupon of a shore, counted from one. -/
def jn (sh : Bool) (j : ℕ) : NFCoupon := (C.jns sh).getD (j - 1) default
/-- The vertex roles of a shore. -/
def vns (sh : Bool) : List VnRole := if sh then C.2.1.2 else C.2.1.1
/-- The edge coupon. -/
def edgeNF : NFCoupon := C.2.2
/-- All coupons. -/
def all : List NFCoupon := C.jns false ++ C.jns true ++ (C.vns false).map Prod.fst ++ (C.vns true).map Prod.fst ++
  [C.edgeNF]
end CpnRoles

/-- `NFTerm` has a primitive-recursive encoding. -/
instance primcodableNFTerm : Primcodable NFTerm :=
  Primcodable.prod (α := ℕ) (β := NFVac × NFVac)
/-- `NFCoupon` has a primitive-recursive encoding. -/
instance primcodableNFCoupon : Primcodable NFCoupon :=
  Primcodable.prod (α := List (ℕ × Bool)) (β := ℕ × List NFTerm)
/-- `VnRole` has a primitive-recursive encoding. -/
instance primcodableVnRole : Primcodable VnRole :=
  Primcodable.prod (α := NFCoupon) (β := ℕ × ℕ × ℕ × ℕ × ℕ)
/-- `CpnRoles` has a primitive-recursive encoding. -/
instance primcodableCpnRoles : Primcodable CpnRoles :=
  Primcodable.prod (α := List NFCoupon × List NFCoupon) (β := (List VnRole × List VnRole) × NFCoupon)

/-- The number carried by the fourth further identity of a shape. -/
def header4 (s : Shape) : ℕ :=
  match s.extra.getD 3 ([], []) with
  | (t :: _, _) => t.2.2
  | _ => 0

/-- **The coupon roles read from a shape.** -/
def cpnRolesOf (s : Shape) : CpnRoles := (Encodable.decode (α := CpnRoles) (header4 s)).getD default

/-- The field pairs of a shore of the cyclic datum (`false` the rows). -/
def shorePairs (d : CycCode) (sh : Bool) : List (ℕ × Pat) := if sh then d.2.2.2.2.2.1 else d.2.2.2.2.1

/-- **The value of a field of the datum at a replica colour**: the sum of the exponents at the four digits in base
`n` weighted by the digit exponents `(1,1,1,3)` (`sortedWeight`), or none (the value `0`) when one digit is outside the
support. -/
def replicaPat (n : ℕ) (f : Pat) (a : ℕ) : Option ℕ :=
  ((List.range 4).map fun i => (f.getD (digit n a i) none).map (sortedWeight i * ·)).foldr
    (fun o acc => o.bind fun x => acc.map (x + ·)) (some 0)

variable (s : Shape) (lay : EvenLayout) (R : EvenRoles) (E : EntRoles) (C : CpnRoles)

/-- The dimension of a word. -/
def wdim (W : Word) : ℕ := (dimsOf R.dim W).prod

/-- The naturality squares of the maps of a coupon for both strands and its normal-form sum. -/
def nfIds (cp : NFCoupon) : List (List MTok × List MTok) :=
  cp.2.2.flatMap (fun t =>
    natMapIds lay.P (uq s lay) (lettersOf R.dim (R.slot false) cp.1) (lettersOf R.dim (R.slot false) (termWord t)) t.1 ++
    natMapIds lay.P (uq s lay) (lettersOf R.dim (R.slot true) cp.1) (lettersOf R.dim (R.slot true) (termWord t)) t.1) ++
  nfDecIds cp.2.1 cp.2.2

/-- A vacuum is a column on a table letter. -/
def vacOK (v : NFVac) : Bool := v.elim true fun b => decide (b.1.1 < R.letters.length) && slotSizeB s b.2 (R.dim b.1.1) 1

/-- **A coupon in normal form is well formed**: at least one term, a word of table letters, slots of their sizes,
literal unit columns of the dimension of its port word. -/
def nfOK (cp : NFCoupon) : Bool :=
  !cp.2.2.isEmpty && cp.1.all (fun a => decide (a.1 < R.letters.length)) && slotSizeB s cp.2.1 (wdim R cp.1) 1 &&
  cp.2.2.all (fun t => slotSizeB s t.1 (wdim R cp.1) (wdim R (termWord t)) && vacOK s R t.2.1 && vacOK s R t.2.2) &&
  (List.range (wdim R cp.1)).all fun a => unitSlotB s (R.unitSlots (wdim R cp.1) a) (wdim R cp.1) a

/-- The flat indices `(τ, f₁, f_p)` of the junction of grade `j`. -/
def jnTri (W1 Wp : Word) : List (ℕ × ℕ × ℕ) :=
  (allAssign (dimsOf R.dim W1)).flatMap fun w => (allAssign (dimsOf R.dim Wp)).map fun y =>
    (flatOf (dimsOf R.dim (bentW W1 ++ bentW Wp)) (w.reverse ++ y.reverse), flatOf (dimsOf R.dim W1) w,
      flatOf (dimsOf R.dim Wp) y)

/-- The junction identities of a shore and a grade. -/
def jnIdsAt (sh : Bool) (j : ℕ) : List (List MTok × List MTok) :=
  jnIds lay.P (uq s lay) (wdim R (E.str sh j).1) (wdim R (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1))
    (E.str sh j).2.2 (E.str sh 1).2.1 (E.str sh (predGrade lay.N j)).2.1 (C.jn sh j).2.1
    (R.unitSlots (wdim R (E.str sh j).1)) (R.unitSlots (wdim R (C.jn sh j).1))
    (R.unitSlots (wdim R (E.str sh 1).1)) (R.unitSlots (wdim R (E.str sh (predGrade lay.N j)).1))
    (jnTri R (E.str sh 1).1 (E.str sh (predGrade lay.N j)).1)

/-- The junction of a shore and a grade is well formed. -/
def jnOK (sh : Bool) (j : ℕ) : Bool :=
  decide ((C.jn sh j).1 = (E.str sh j).1 ++ (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1)) &&
  decide (0 < wdim R (E.str sh j).1) && nfOK s R (C.jn sh j)

/-- The pairs `(f_t, [(τ, f_z)])` of a vertex coupon on `W̄_g ++ Z̄`. -/
def vnPairs (Wg Z : Word) : List (ℕ × List (ℕ × ℕ)) :=
  (allAssign (dimsOf R.dim Wg)).map fun t => (flatOf (dimsOf R.dim Wg) t,
    (allAssign (dimsOf R.dim Z)).map fun z => (flatOf (dimsOf R.dim (bentW Wg ++ Z)) (t.reverse ++ z),
      flatOf (dimsOf R.dim Z) z))

/-- The decoder of a vertex coupon. -/
def vnDec (v : VnRole) : RoleDecoder := R.decoders.getD v.2.1 default

/-- The vertex identities of a shore and a normalized state `n` at the cyclic datum `d`. -/
def vnIdsAt (d : CycCode) (sh : Bool) (n : ℕ) : List (List MTok × List MTok) :=
  let v := (C.vns sh).getD n default
  vnIds lay.P (uq s lay) v.1.2.1 (vnDec R v).2.2.2 v.2.2.2.1 E.zslot (E.gauge sh) (E.str sh v.2.2.1).2.1 v.2.2.1
    (R.unitSlots (wdim R v.1.1)) (R.unitSlots (wdim R (vnDec R v).2.2.1)) (R.unitSlots (wdim R (E.str sh v.2.2.1).1))
    (replicaPat d.2.2.1 ((shorePairs d sh).getD v.2.2.2.2.2 (0, [])).2)
    (vnPairs R (E.str sh v.2.2.1).1 (vnDec R v).2.2.1) ++
  [(bin (slotTok v.2.2.2.1) (slotTok v.2.2.2.2.1) 2, [(1, 1, 0)])]

/-- The vertex coupon of a shore and a normalized state is well formed. -/
def vnOK (sh : Bool) (n : ℕ) : Bool :=
  let v := (C.vns sh).getD n default
  decide (v.2.1 < R.decoders.length) && decide ((vnDec R v).2.1 = sh) && decide (1 ≤ v.2.2.1) &&
  decide (v.2.2.1 ≤ lay.N) && decide (v.1.1 = bentW (E.str sh v.2.2.1).1 ++ (vnDec R v).2.2.1) &&
  decide (0 < wdim R (vnDec R v).2.2.1) &&
  ((List.range (wdim R (vnDec R v).2.2.1)).all fun a =>
    unitSlotB s (R.unitSlots (wdim R (vnDec R v).2.2.1) a) (wdim R (vnDec R v).2.2.1) a) &&
  slotSizeB s v.2.2.2.1 1 1 && slotSizeB s v.2.2.2.2.1 1 1 && nfOK s R v.1

/-- **The coverage of the field pairs by vertex coupons** (Lemma 14.20, `VertexStates`): for every field pair `p` of the
shore with a nonzero pattern and every grade `1 ≤ g ≤ N` with `2g ≡ k_p` modulo the grade modulus `d.2.1` of the
datum, a vertex coupon of the shore serves `p` at the grade `g`. -/
def coverB (d : CycCode) (sh : Bool) : Bool :=
  (List.range (shorePairs d sh).length).all fun p => patZero ((shorePairs d sh).getD p (0, [])).2 ||
    (List.range lay.N).all fun g => !decide (2 * (g + 1) % d.2.1 = ((shorePairs d sh).getD p (0, [])).1 % d.2.1) ||
      (C.vns sh).any fun v => decide (v.2.2.2.2.2 = p) && decide (v.2.2.1 = g + 1)

/-- **The identities of the coupons** at the cyclic datum `d`. -/
def cpnIds (d : CycCode) : List (List MTok × List MTok) :=
  ([false, true].flatMap fun sh => (List.range lay.N).flatMap fun j => jnIdsAt s lay R E C sh (j + 1)) ++
  ([false, true].flatMap fun sh => (List.range (C.vns sh).length).flatMap fun n => vnIdsAt s lay R E C d sh n) ++
  C.all.flatMap (nfIds s lay R)

/-- **The coupon roles are well formed** at the cyclic datum `d`, and the grade modulus `d.2.1` of the datum divides
`2N` (Theorem 42.1, test 1: the half-degrees are read modulo `h = N`, so that `2j` agrees with the degree modulo `h`
and hence modulo `d_s`). -/
def cpnOK (d : CycCode) : Bool :=
  entOK s lay R E &&
  ([false, true].all fun sh => decide ((C.jns sh).length = lay.N) &&
    ((List.range lay.N).all fun j => jnOK s lay R E C sh (j + 1)) &&
    ((C.vns sh).all fun v => decide (v.2.2.2.2.2 < (shorePairs d sh).length)) &&
    coverB lay C d sh &&
    ((List.range (C.vns sh).length).all fun n => vnOK s lay R E C sh n)) &&
  decide (C.edgeNF.1 = (E.str true 1).1 ++ (E.str false 1).1) && decide (C.edgeNF.2.1 = E.edge) &&
  nfOK s R C.edgeNF && decide (d.2.1 ∣ 2 * lay.N)

/-- **The identities of the coupons required of an even certificate** (Theorem 42.1, test 1). -/
def cpnOf (_c : SheetCode) (cc : Option CycCode) (s : Shape) (lay : EvenLayout) : Ids :=
  cc.elim [badId] fun d =>
    if cpnOK s lay (rolesOf s) (entRolesOf s) (cpnRolesOf s) d then
      cpnIds s lay (rolesOf s) (entRolesOf s) (cpnRolesOf s) d
    else [badId]

/-! ### Words and assignments -/

/-- Every member of the enumeration of assignments of a word is a valid assignment. -/
theorem valid_of_mem_allAssign (dim : ℕ → ℕ) : ∀ {W : Word} {y : List ℕ}, y ∈ allAssign (dimsOf dim W) → Valid dim W y
  | [], y, h => by simp [allAssign, dimsOf] at h; subst h; exact List.Forall₂.nil
  | x :: W, y, h => by
    simp only [dimsOf, List.map_cons, allAssign, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨a, ha, y', hy', rfl⟩ := h
    exact List.Forall₂.cons ha (valid_of_mem_allAssign dim hy')

/-- When all dimensions are positive, the enumeration of assignments is nonempty. -/
theorem allAssign_ne_nil : ∀ {ds : List ℕ}, 0 < ds.prod → allAssign ds ≠ []
  | [], _ => by simp [allAssign]
  | d :: ds, h => by
    simp only [List.prod_cons] at h
    have hd : 0 < d := Nat.pos_of_mul_pos_right h
    have hds : 0 < ds.prod := Nat.pos_of_mul_pos_left h
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (allAssign_ne_nil hds)
    intro he
    have : (0 :: y) ∈ allAssign (d :: ds) := by
      simp only [allAssign, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨0, hd, y, hy, rfl⟩
    rw [he] at this
    exact List.not_mem_nil this

/-- The dimension list of a concatenated word is the concatenation of the dimension lists. -/
theorem dimsOf_append (dim : ℕ → ℕ) (V W : Word) : dimsOf dim (V ++ W) = dimsOf dim V ++ dimsOf dim W := by
  simp [dimsOf]

/-- Valid assignments of two words concatenate to a valid assignment of the concatenated word. -/
theorem valid_append {dim : ℕ → ℕ} {V W : Word} {v w : List ℕ} (hv : Valid dim V v) (hw : Valid dim W w) :
    Valid dim (V ++ W) (v ++ w) := List.rel_append hv hw

/-- The reverse of a valid assignment of a word is a valid assignment of its bent word. -/
theorem valid_bentW {dim : ℕ → ℕ} {W : Word} {y : List ℕ} (h : Valid dim W y) : Valid dim (bentW W) y.reverse := by
  unfold bentW Valid
  rw [List.forall₂_map_left_iff]
  exact List.forall₂_reverse_iff.2 h

/-- The flat index of a concatenated assignment is `flatOf ds₁ y₁ · ∏ ds₂ + flatOf ds₂ y₂`. -/
theorem flatOf_append : ∀ (ds₁ ds₂ : List ℕ) (y₁ y₂ : List ℕ), y₁.length = ds₁.length →
    flatOf (ds₁ ++ ds₂) (y₁ ++ y₂) = flatOf ds₁ y₁ * ds₂.prod + flatOf ds₂ y₂
  | [], ds₂, [], y₂, _ => by simp [flatOf]
  | d :: ds₁, ds₂, a :: y₁, y₂, h => by
    simp only [List.cons_append, flatOf, List.prod_append, List.length_cons, Nat.add_right_cancel_iff] at h ⊢
    rw [flatOf_append ds₁ ds₂ y₁ y₂ h]
    ring
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

/-- The flat index of a valid assignment is below the product of the dimensions. -/
theorem flat_lt_of_valid {dim : ℕ → ℕ} {W : Word} {y : List ℕ} (h : Valid dim W y) :
    flatOf (dimsOf dim W) y < (dimsOf dim W).prod := flatOf_lt (valid_forall₂ h)

/-- A valid assignment of a word has one entry per dimension. -/
theorem length_of_valid {dim : ℕ → ℕ} {W : Word} {y : List ℕ} (h : Valid dim W y) :
    y.length = (dimsOf dim W).length := (valid_forall₂ h).length_eq.symm

/-! ### The laws of the coupons -/

variable (A : ℕ → FM)

/-- **The laws of the coupons** (Theorem 42.1, test 1; Lemma 14.20), with the grade modulus of the datum
dividing `2N`. -/
structure CpnLaws (d : CycCode) : Prop where
  nat : ∀ cp ∈ C.all, ∀ t ∈ cp.2.2, ∀ sh, IsNaturalMap R.dim lay.P (passR s lay A R sh) (termWord t) cp.1
    (fun y x => (evenAug s lay).mat A t.1 (flatOf (dimsOf R.dim cp.1) y) (flatOf (dimsOf R.dim (termWord t)) x))
  dec : ∀ cp ∈ C.all, ∀ a < wdim R cp.1, (evenAug s lay).mat A cp.2.1 a 0 =
    (cp.2.2.map fun t => ∑ c ∈ range (vacDim R.dim t.2.1 * vacDim R.dim t.2.2),
      (evenAug s lay).mat A t.1 a c * fkron (vacDim R.dim t.2.1) 1 (vacDim R.dim t.2.2) 1
        (vacM ((evenAug s lay).mat A) t.2.1) (vacM ((evenAug s lay).mat A) t.2.2) c 0).sum
  jnWord : ∀ sh j, 1 ≤ j → j ≤ lay.N →
    (C.jn sh j).1 = (E.str sh j).1 ++ (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1)
  jn : ∀ sh j, 1 ≤ j → j ≤ lay.N → ∀ x < lay.P, ∀ w y'', Valid R.dim (E.str sh 1).1 w →
    Valid R.dim (E.str sh (predGrade lay.N j)).1 y'' →
    sumOver R.dim (E.str sh j).1 (fun y => (evenAug s lay).mat A (C.jn sh j).2.1
        (flatOf (dimsOf R.dim (C.jn sh j).1) (y ++ (w.reverse ++ y''.reverse))) 0 *
      (evenAug s lay).mat A (E.str sh j).2.1 (flatOf (dimsOf R.dim (E.str sh j).1) y) x) =
    (evenAug s lay).mat A (E.str sh 1).2.1 (flatOf (dimsOf R.dim (E.str sh 1).1) w) x *
      (evenAug s lay).mat A (E.str sh (predGrade lay.N j)).2.1
        (flatOf (dimsOf R.dim (E.str sh (predGrade lay.N j)).1) y'') x
  vnPair : ∀ sh, ∀ v ∈ C.vns sh, v.2.2.2.2.2 < (shorePairs d sh).length
  cover : ∀ sh, ∀ p < (shorePairs d sh).length, patZero ((shorePairs d sh).getD p (0, [])).2 = false →
    ∀ g, 1 ≤ g → g ≤ lay.N → 2 * g % d.2.1 = ((shorePairs d sh).getD p (0, [])).1 % d.2.1 →
      ∃ v ∈ C.vns sh, v.2.2.2.2.2 = p ∧ v.2.2.1 = g
  vnShape : ∀ sh, ∀ n < (C.vns sh).length, (vnDec R ((C.vns sh).getD n default)).2.1 = sh ∧
    1 ≤ ((C.vns sh).getD n default).2.2.1 ∧ ((C.vns sh).getD n default).2.2.1 ≤ lay.N ∧
    ((C.vns sh).getD n default).1.1 = bentW (E.str sh ((C.vns sh).getD n default).2.2.1).1 ++
      (vnDec R ((C.vns sh).getD n default)).2.2.1 ∧
    (evenAug s lay).mat A ((C.vns sh).getD n default).2.2.2.1 0 0 *
      (evenAug s lay).mat A ((C.vns sh).getD n default).2.2.2.2.1 0 0 = 1
  vn : ∀ sh, ∀ n < (C.vns sh).length, ∀ a < lay.P, ∀ t,
    Valid R.dim (E.str sh ((C.vns sh).getD n default).2.2.1).1 t →
    sumOver R.dim (vnDec R ((C.vns sh).getD n default)).2.2.1 (fun z =>
      (evenAug s lay).mat A ((C.vns sh).getD n default).1.2.1
        (flatOf (dimsOf R.dim ((C.vns sh).getD n default).1.1) (t.reverse ++ z)) 0 *
      (evenAug s lay).mat A (vnDec R ((C.vns sh).getD n default)).2.2.2 a
        (flatOf (dimsOf R.dim (vnDec R ((C.vns sh).getD n default)).2.2.1) z)) =
    (replicaPat d.2.2.1 ((shorePairs d sh).getD ((C.vns sh).getD n default).2.2.2.2.2 (0, [])).2 a).elim 0
      fun e =>
      (evenAug s lay).mat A ((C.vns sh).getD n default).2.2.2.1 0 0 * ((evenAug s lay).mat A E.zslot 0 0 ^ e *
        ((evenAug s lay).mat A (E.gauge sh) a 0 ^ ((C.vns sh).getD n default).2.2.1 *
          (evenAug s lay).mat A (E.str sh ((C.vns sh).getD n default).2.2.1).2.1
            (flatOf (dimsOf R.dim (E.str sh ((C.vns sh).getD n default).2.2.1).1) t) a))
  edge : C.edgeNF.1 = (E.str true 1).1 ++ (E.str false 1).1 ∧ C.edgeNF.2.1 = E.edge
  modDvd : d.2.1 ∣ 2 * lay.N

variable {s lay R E C A}

/-! ### Soundness -/

/-- The string of grade `j`, for `1 ≤ j ≤ N`, is among the listed strings. -/
theorem str_mem_grade {sh : Bool} (hlen : (E.strings sh).length = lay.N) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ lay.N) :
    E.str sh j ∈ E.strings sh := by
  simp only [EntRoles.str]
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

/-- With literal entries and a passing entrance check, there are `N` strings on each shore and each
    satisfies the string facts. -/
theorem str_facts {L : List ℝ} (hl : (evenAug s lay).Lits L A) (hok : entOK s lay R E = true) (sh : Bool) :
    (E.strings sh).length = lay.N ∧ ∀ S ∈ E.strings sh,
      (∀ a ∈ S.1, a.1 < R.letters.length) ∧
      ((evenAug s lay).rows S.2.1 = strDim R S ∧ (evenAug s lay).cols S.2.1 = lay.P) ∧
      ((evenAug s lay).rows S.2.2 = lay.P ∧ (evenAug s lay).cols S.2.2 = strDim R S) ∧
      ∀ a < strDim R S, (evenAug s lay).rows (R.unitSlots (strDim R S) a) = strDim R S ∧
        (evenAug s lay).cols (R.unitSlots (strDim R S) a) = 1 ∧
        (evenAug s lay).mat A (R.unitSlots (strDim R S) a) = unitCol (strDim R S) a := by
  simp only [entOK, Bool.and_eq_true] at hok
  have hs : strOK s lay R E sh = true := by cases sh <;> (first | (clear * -; tauto) | tauto)
  simp only [strOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  refine ⟨hs.1, fun S hS => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs.2 S hS
  exact ⟨h1, slotSize_aug h2, slotSize_aug h3, fun a ha => unitSlot_aug hl (h4 a (List.mem_range.2 ha))⟩

/-- Under the entrance identities, the two string slots of every string are transposes of each
    other. -/
theorem ent_trans {L : List ℝ} (hl : (evenAug s lay).Lits L A) (hok : entOK s lay R E = true) {t n : ℕ}
    {cE : List (List ℕ)}
    (hE : ∀ e ∈ entIds s lay R E t n cE, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e) :
    ∀ sh, ∀ S ∈ E.strings sh, ∀ a < strDim R S, ∀ i < lay.P,
      (evenAug s lay).mat A S.2.2 i a = (evenAug s lay).mat A S.2.1 a i := by
  intro sh S hS
  have hu := fun a (ha : a < lay.P) => uq_unit (s := s) hl ha
  obtain ⟨-, hV, hVT, hw⟩ := (str_facts hl hok sh).2 S hS
  refine trans_of_ids hu hw hV hVT fun e he => hE e ?_
  have hm : e ∈ strIds s lay R sh S := List.mem_append_right _ he
  simp only [entIds, List.mem_append]
  cases sh
  · exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨S, hS, hm⟩)))
  · exact Or.inl (Or.inr (List.mem_flatMap.2 ⟨S, hS, hm⟩))

/-- The identities of every junction coupon are coupon identities. -/
theorem mem_cpn_jn {d : CycCode} {sh : Bool} {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ lay.N) {e : List MTok × List MTok}
    (he : e ∈ jnIdsAt s lay R E C sh j) : e ∈ cpnIds s lay R E C d := by
  simp only [cpnIds, List.mem_append]
  refine Or.inl (Or.inl (List.mem_flatMap.2 ⟨sh, by cases sh <;> simp, List.mem_flatMap.2 ⟨j - 1,
    List.mem_range.2 (by omega), ?_⟩⟩))
  rwa [Nat.sub_add_cancel h1]

/-- The identities of every vertex coupon are coupon identities. -/
theorem mem_cpn_vn {d : CycCode} {sh : Bool} {n : ℕ} (hn : n < (C.vns sh).length) {e : List MTok × List MTok}
    (he : e ∈ vnIdsAt s lay R E C d sh n) : e ∈ cpnIds s lay R E C d := by
  simp only [cpnIds, List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.2 ⟨sh, by cases sh <;> simp, List.mem_flatMap.2 ⟨n,
    List.mem_range.2 hn, he⟩⟩))

/-- The identities of every normal form coupon are coupon identities. -/
theorem mem_cpn_nf {d : CycCode} {cp : NFCoupon} (hcp : cp ∈ C.all) {e : List MTok × List MTok}
    (he : e ∈ nfIds s lay R cp) : e ∈ cpnIds s lay R E C d := by
  simp only [cpnIds, List.mem_append]
  exact Or.inr (List.mem_flatMap.2 ⟨cp, hcp, he⟩)

/-- A passing coupon check passes the entrance check and lists, on each shore, `N` joins that pass
    their checks. -/
theorem cpnOK_parts {d : CycCode} (hok : cpnOK s lay R E C d = true) :
    entOK s lay R E = true ∧ (∀ sh, (C.jns sh).length = lay.N ∧ (∀ j < lay.N, jnOK s lay R E C sh (j + 1) = true) ∧
      (∀ v ∈ C.vns sh, v.2.2.2.2.2 < (shorePairs d sh).length) ∧ coverB lay C d sh = true ∧
      ∀ n < (C.vns sh).length, vnOK s lay R E C sh n = true) ∧
    C.edgeNF.1 = (E.str true 1).1 ++ (E.str false 1).1 ∧ C.edgeNF.2.1 = E.edge ∧ nfOK s R C.edgeNF = true ∧
      d.2.1 ∣ 2 * lay.N := by
  simp only [cpnOK, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨hE, ⟨⟨⟨⟨hL1, hL2⟩, hL3⟩, hL5⟩, hL4⟩, ⟨⟨⟨⟨hR1, hR2⟩, hR3⟩, hR5⟩, hR4⟩⟩, he1⟩, he2⟩, he3⟩, hmod⟩ := hok
  exact ⟨hE, fun sh => by cases sh; exacts [⟨hL1, hL2, hL3, hL5, hL4⟩, ⟨hR1, hR2, hR3, hR5, hR4⟩], he1, he2, he3,
    hmod⟩

/-- The join of grade `j`, for `1 ≤ j ≤ N`, is among the listed joins. -/
theorem jn_mem_jns {sh : Bool} (hlen : (C.jns sh).length = lay.N) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ lay.N) :
    C.jn sh j ∈ C.jns sh := by
  simp only [CpnRoles.jn]
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

/-- Under a passing coupon check, every listed normal form passes its check. -/
theorem nfOK_of_all {d : CycCode} (hok : cpnOK s lay R E C d = true) : ∀ cp ∈ C.all, nfOK s R cp = true := by
  obtain ⟨-, hsh, -, -, he, -⟩ := cpnOK_parts hok
  have jnOK' : ∀ sh, ∀ cp ∈ C.jns sh, nfOK s R cp = true := by
    intro sh cp hcp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcp
    obtain ⟨hlen, hj, -, -, -⟩ := hsh sh
    have := hj i (by omega)
    simp only [jnOK, Bool.and_eq_true] at this
    have e : C.jn sh (i + 1) = (C.jns sh)[i] := by
      simp only [CpnRoles.jn, Nat.add_sub_cancel]
      rw [List.getD_eq_getElem]
    rw [← e]
    exact this.2
  have vnOK' : ∀ sh, ∀ cp ∈ (C.vns sh).map Prod.fst, nfOK s R cp = true := by
    intro sh cp hcp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hcp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨-, -, -, -, hn⟩ := hsh sh
    have := hn i hi
    simp only [vnOK, Bool.and_eq_true] at this
    have e : (C.vns sh).getD i default = (C.vns sh)[i] := by rw [List.getD_eq_getElem]
    rw [← e]
    exact this.2
  intro cp hcp
  simp only [CpnRoles.all, List.mem_append, List.mem_singleton] at hcp
  rcases hcp with ((((h | h) | h) | h) | rfl)
  · exact jnOK' false cp h
  · exact jnOK' true cp h
  · exact vnOK' false cp h
  · exact vnOK' true cp h
  · exact he

/-- **The laws of the coupons from their identities** (with the identities of the entrance for the transposes of
the class vectors). -/
theorem cpnLaws_of {L : List ℝ} (hl : (evenAug s lay).Lits L A) {d : CycCode} (hok : cpnOK s lay R E C d = true)
    {t n : ℕ} {cE : List (List ℕ)}
    (hE : ∀ e ∈ entIds s lay R E t n cE, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e)
    (h : ∀ e ∈ cpnIds s lay R E C d, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e) :
    CpnLaws s lay R E C A d := by
  obtain ⟨hent, hsh, he1, he2, -, hmod⟩ := cpnOK_parts hok
  have hent' := hent
  simp only [entOK, Bool.and_eq_true, decide_eq_true_eq] at hent'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, hN⟩, hZ⟩, hgL⟩, hgR⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hent'
  have hR' := hR
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR'
  obtain ⟨⟨⟨⟨⟨hP, -⟩, -⟩, -⟩, -⟩, hdec⟩ := hR'
  have hu := fun a (ha : a < lay.P) => uq_unit (s := s) hl ha
  have hnf := nfOK_of_all hok
  have trans := ent_trans hl hent hE
  have hg : ∀ sh, (evenAug s lay).rows (E.gauge sh) = lay.P ∧ (evenAug s lay).cols (E.gauge sh) = 1 := by
    intro sh; cases sh; exacts [slotSize_aug hgL, slotSize_aug hgR]
  -- the facts of a well formed coupon
  have nfF : ∀ cp ∈ C.all, cp.2.2 ≠ [] ∧ (∀ a ∈ cp.1, a.1 < R.letters.length) ∧
      ((evenAug s lay).rows cp.2.1 = wdim R cp.1 ∧ (evenAug s lay).cols cp.2.1 = 1) ∧
      (∀ t ∈ cp.2.2, ((evenAug s lay).rows t.1 = wdim R cp.1 ∧
        (evenAug s lay).cols t.1 = wdim R (termWord t)) ∧ vacOK s R t.2.1 = true ∧ vacOK s R t.2.2 = true) ∧
      ∀ a < wdim R cp.1, (evenAug s lay).rows (R.unitSlots (wdim R cp.1) a) = wdim R cp.1 ∧
        (evenAug s lay).cols (R.unitSlots (wdim R cp.1) a) = 1 ∧
        (evenAug s lay).mat A (R.unitSlots (wdim R cp.1) a) = unitCol (wdim R cp.1) a := by
    intro cp hcp
    have h0 := hnf cp hcp
    simp only [nfOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at h0
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h0
    refine ⟨h1, h2, slotSize_aug h3, fun t ht => ?_, fun a ha => unitSlot_aug hl (h5 a (List.mem_range.2 ha))⟩
    obtain ⟨⟨h6, h7⟩, h8⟩ := h4 t ht
    exact ⟨slotSize_aug h6, h7, h8⟩
  have vacF : ∀ v : NFVac, vacOK s R v = true → (∀ b, v = some b → (evenAug s lay).rows b.2 = R.dim b.1.1 ∧
      (evenAug s lay).cols b.2 = 1) ∧ ∀ a ∈ vacWord v, a.1 < R.letters.length := by
    intro v hv
    rcases v with _ | b
    · refine ⟨fun _ hb => absurd hb (by simp), fun a ha => ?_⟩
      simp [vacWord] at ha
    · simp only [vacOK, Option.elim, Bool.and_eq_true, decide_eq_true_eq] at hv
      refine ⟨fun b' hb => ?_, fun a ha => ?_⟩
      · cases hb; exact slotSize_aug hv.2
      · simp only [vacWord, Option.elim, List.mem_singleton] at ha
        subst ha; exact hv.1
  refine ⟨?nat, ?dec, ?jnWord, ?jn, fun sh => (hsh sh).2.2.1, ?cover, ?vnShape, ?vn, ⟨he1, he2⟩, hmod⟩
  case cover =>
    intro sh p hp hz g hg1 hgN hmod
    have hc := (hsh sh).2.2.2.1
    simp only [coverB, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    rcases hc p hp with hz' | hc'
    · rw [hz] at hz'; exact absurd hz' (by simp)
    · rcases hc' (g - 1) (by omega) with hn | ⟨v, hv, h1, h2⟩
      · exact absurd (by rw [Nat.sub_add_cancel hg1]; exact hmod) hn
      · exact ⟨v, hv, h1, by omega⟩
  case nat =>
    intro cp hcp tm htm sh
    obtain ⟨-, hY, -, hT, -⟩ := nfF cp hcp
    obtain ⟨hJ, hvB, hvA⟩ := hT tm htm
    have hX : ∀ a ∈ termWord tm, a.1 < R.letters.length := by
      intro a ha
      simp only [termWord, List.mem_append] at ha
      rcases ha with ha | ha
      exacts [(vacF _ hvB).2 a ha, (vacF _ hvA).2 a ha]
    refine naturalMap_of_ids R.dim (R.slot sh) hP hu (termWord tm) cp.1 (slotSizes_of_rolesOK hR hX sh)
      (slotSizes_of_rolesOK hR hY sh) hJ fun e he => h e (mem_cpn_nf hcp ?_)
    simp only [nfIds, List.mem_append]
    refine Or.inl (List.mem_flatMap.2 ⟨tm, htm, ?_⟩)
    cases sh
    · exact List.mem_append_left _ he
    · exact List.mem_append_right _ he
  case dec =>
    intro cp hcp a ha
    obtain ⟨hne, -, hS, hT, -⟩ := nfF cp hcp
    exact nfDec_of_ids R.dim hne hS (fun tm htm => (hT tm htm).1)
      (fun tm htm => ⟨(vacF _ (hT tm htm).2.1).1, (vacF _ (hT tm htm).2.2).1⟩)
      (fun e he => h e (mem_cpn_nf hcp (List.mem_append_right _ he))) a ha
  case jnWord =>
    intro sh j h1 hj
    have := (hsh sh).2.1 (j - 1) (by omega)
    rw [Nat.sub_add_cancel h1] at this
    simp only [jnOK, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1
  case jn =>
    intro sh j h1 hj x hx w y'' hw hy
    have hlen := (str_facts hl hent sh).1
    have hpg1 : 1 ≤ predGrade lay.N j := by unfold predGrade; split_ifs <;> omega
    have hpgN : predGrade lay.N j ≤ lay.N := by unfold predGrade; split_ifs <;> omega
    have mj := str_mem_grade hlen h1 hj
    have m1 := str_mem_grade (sh := sh) hlen le_rfl (by omega)
    have mp := str_mem_grade hlen hpg1 hpgN
    obtain ⟨-, -, hVTj, hwj⟩ := (str_facts hl hent sh).2 _ mj
    obtain ⟨-, hV1, -, hw1⟩ := (str_facts hl hent sh).2 _ m1
    obtain ⟨-, hVp, -, hwp⟩ := (str_facts hl hent sh).2 _ mp
    have hok' := (hsh sh).2.1 (j - 1) (by omega)
    rw [Nat.sub_add_cancel h1] at hok'
    simp only [jnOK, Bool.and_eq_true, decide_eq_true_eq] at hok'
    obtain ⟨⟨hW, hdj⟩, -⟩ := hok'
    have hcp : C.jn sh j ∈ C.all := by
      simp only [CpnRoles.all, List.mem_append]
      have := jn_mem_jns (hsh sh).1 h1 hj
      cases sh
      · exact Or.inl (Or.inl (Or.inl (Or.inl this)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr this)))
    obtain ⟨-, -, hS, -, hwS⟩ := nfF _ hcp
    have hdim : wdim R (C.jn sh j).1 = wdim R (E.str sh j).1 *
        wdim R (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1) := by
      rw [hW]; simp only [wdim, dimsOf_append, List.prod_append]
    have hS' : (evenAug s lay).rows (C.jn sh j).2.1 = wdim R (E.str sh j).1 *
        wdim R (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1) ∧
        (evenAug s lay).cols (C.jn sh j).2.1 = 1 := ⟨hS.1.trans hdim, hS.2⟩
    have hwS' : ∀ a < wdim R (E.str sh j).1 * wdim R (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1),
        (evenAug s lay).rows (R.unitSlots (wdim R (C.jn sh j).1) a) = wdim R (E.str sh j).1 *
          wdim R (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1) ∧
        (evenAug s lay).cols (R.unitSlots (wdim R (C.jn sh j).1) a) = 1 ∧
        (evenAug s lay).mat A (R.unitSlots (wdim R (C.jn sh j).1) a) = unitCol (wdim R (E.str sh j).1 *
          wdim R (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1)) a := by
      intro a ha
      have := hwS a (hdim ▸ ha)
      exact ⟨this.1.trans hdim, this.2.1, this.2.2.trans (by rw [hdim])⟩
    have hvT : Valid R.dim (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1) (w.reverse ++ y''.reverse) :=
      valid_append (valid_bentW hw) (valid_bentW hy)
    have key := jn_of_ids (q := lay.P) (u := uq s lay) (mat := (evenAug s lay).mat A)
      (rows := (evenAug s lay).rows) (cols := (evenAug s lay).cols) hdj hu hwj hwS' hw1 hwp hVTj hV1 hVp hS'
      (tri := jnTri R (E.str sh 1).1 (E.str sh (predGrade lay.N j)).1)
      (fun e he => h e (mem_cpn_jn (d := d) (sh := sh) h1 hj he)) x hx
      (flatOf (dimsOf R.dim (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1)) (w.reverse ++ y''.reverse),
        flatOf (dimsOf R.dim (E.str sh 1).1) w, flatOf (dimsOf R.dim (E.str sh (predGrade lay.N j)).1) y'')
      (List.mem_flatMap.2 ⟨w, mem_allAssign R.dim hw, List.mem_map.2 ⟨y'', mem_allAssign R.dim hy, rfl⟩⟩)
      (flat_lt_of_valid hvT) (flat_lt_of_valid hw) (flat_lt_of_valid hy)
    simp only at key
    rw [hW, SymPlGH.Record.Direct.sumOver_congr R.dim (g := fun y => (fun c =>
        (evenAug s lay).mat A (C.jn sh j).2.1 (c * wdim R (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1) +
          flatOf (dimsOf R.dim (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1))
            (w.reverse ++ y''.reverse)) 0 * (evenAug s lay).mat A (E.str sh j).2.1 c x)
        (flatOf (dimsOf R.dim (E.str sh j).1) y)) (E.str sh j).1 (fun y hy' => by
          rw [dimsOf_append R.dim (E.str sh j).1, flatOf_append _ _ _ _ (length_of_valid hy')]
          rfl),
      sumOver_eq_flat R.dim (fun c =>
        (evenAug s lay).mat A (C.jn sh j).2.1 (c * wdim R (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1) +
          flatOf (dimsOf R.dim (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1))
            (w.reverse ++ y''.reverse)) 0 * (evenAug s lay).mat A (E.str sh j).2.1 c x) (E.str sh j).1,
      ← key, list_map_range_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [trans sh _ mj c (Finset.mem_range.1 hc) x hx, mul_comm]
  case vnShape =>
    intro sh n hn
    have hv := (hsh sh).2.2.2.2 n hn
    simp only [vnOK, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hsh'⟩, hg1⟩, hgN⟩, hW⟩, -⟩, -⟩, hC⟩, hCi⟩, -⟩ := hv
    refine ⟨hsh', hg1, hgN, hW, ?_⟩
    have sl : ∀ {k r c : ℕ}, (evenAug s lay).rows k = r ∧ (evenAug s lay).cols k = c →
        Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols (slotTok k)
          (r, c, (evenAug s lay).mat A k) := by
      intro k r c hk
      have := ev_slot (o := fOps ((evenAug s lay).mat A)) (rows := (evenAug s lay).rows)
        (cols := (evenAug s lay).cols) k
      rwa [hk.1, hk.2] at this
    have := pairAt_eq (Ev.mul (sl (slotSize_aug hC)) (sl (slotSize_aug hCi)) rfl) (ev_id 1)
      (h _ (mem_cpn_vn (d := d) hn (List.mem_append_right _ List.mem_cons_self)))
    have e := congrFun (congrFun this 0) 0
    simpa [fbox, fOps, fmul11, fid] using e
  case vn =>
    intro sh n hn a ha t ht
    have hv := (hsh sh).2.2.2.2 n hn
    simp only [vnOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hv
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, -⟩, hg1⟩, hgN⟩, hW⟩, hdZ⟩, hwZ⟩, hC⟩, -⟩, -⟩ := hv
    have hlen := (str_facts hl hent sh).1
    have mg := str_mem_grade hlen hg1 hgN
    obtain ⟨-, hVg, -, hwg⟩ := (str_facts hl hent sh).2 _ mg
    have hcp : ((C.vns sh).getD n default).1 ∈ C.all := by
      simp only [CpnRoles.all, List.mem_append]
      have hm : ((C.vns sh).getD n default).1 ∈ (C.vns sh).map Prod.fst := by
        rw [List.getD_eq_getElem _ _ hn]
        exact List.mem_map_of_mem (List.getElem_mem hn)
      cases sh
      · exact Or.inl (Or.inl (Or.inr hm))
      · exact Or.inl (Or.inr hm)
    obtain ⟨-, -, hS, -, hwS⟩ := nfF _ hcp
    have hDm : vnDec R ((C.vns sh).getD n default) ∈ R.decoders := by
      unfold vnDec
      rw [List.getD_eq_getElem _ _ hdi]
      exact List.getElem_mem _
    obtain ⟨hD, -⟩ := hdec _ hDm
    have key := vn_of_ids (q := lay.P) (u := uq s lay) (mat := (evenAug s lay).mat A)
      (rows := (evenAug s lay).rows) (cols := (evenAug s lay).cols)
      (fld := replicaPat d.2.2.1 ((shorePairs d sh).getD ((C.vns sh).getD n default).2.2.2.2.2 (0, [])).2)
      (pairs := vnPairs R (E.str sh ((C.vns sh).getD n default).2.2.1).1
        (vnDec R ((C.vns sh).getD n default)).2.2.1)
      hu hwS (fun a ha => unitSlot_aug hl (hwZ a ha)) hwg hS (slotSize_aug hD) (slotSize_aug hC) (slotSize_aug hZ)
      (hg sh) hVg (fun e he => h e (mem_cpn_vn (d := d) hn (List.mem_append_left _ he))) a ha _
      (List.mem_map.2 ⟨t, mem_allAssign R.dim ht, rfl⟩)
      (by simpa using allAssign_ne_nil hdZ) (flat_lt_of_valid ht) (by
        intro z hz
        obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
        have vz := valid_of_mem_allAssign R.dim hz'
        refine ⟨?_, flat_lt_of_valid vz⟩
        have := flat_lt_of_valid (valid_append (valid_bentW ht) vz)
        simp only [wdim, hW]
        exact this)
    rw [sumOver_allAssign, ← key, hW]
    simp only [List.map_map]
    rfl

/-- **The laws of the coupons at a passing certificate**: at matrices of the augmented shape with its literals and
further identities, the even checks with identities containing `entOf` and `cpnOf` give the laws of the coupons at
the cyclic datum of the certificate. -/
theorem cpnLaws_of_extra {more : MoreIds} (hent : ∀ c cc s lay, ∀ e ∈ entOf c cc s lay, e ∈ more c cc s lay)
    (hcpn : ∀ c cc s lay, ∀ e ∈ cpnOf c cc s lay, e ∈ more c cc s lay) {c : SheetCode} {d : CycCode} {L : List ℝ}
    {s : Shape} {A : ℕ → FM} (hv : evenValid more c (some d) s = true) (hl : (evenAug s (layOf s)).Lits L A)
    (hex : (evenAug s (layOf s)).Extra A) :
    CpnLaws s (layOf s) (rolesOf s) (entRolesOf s) (cpnRolesOf s) A d := by
  have hm := evenValid_more hv
  have hx : ∀ e ∈ s.extra, PairAt ((evenAug s (layOf s)).mat A) (evenAug s (layOf s)).rows
      (evenAug s (layOf s)).cols e := fun e he =>
    hex e (by rw [evenAug_extra]; exact List.mem_append_left _ (List.mem_append_left _ he))
  by_cases hok : cpnOK s (layOf s) (rolesOf s) (entRolesOf s) (cpnRolesOf s) d = true
  · have hE := (cpnOK_parts hok).1
    refine cpnLaws_of hl hok (t := d.1) (n := d.2.2.1) (cE := d.2.2.2.1) (fun e he => hx e (hm e (hent _ _ _ _ e ?_)))
      fun e he => hx e (hm e (hcpn _ _ _ _ e ?_))
    · simp only [entOf, Option.elim, hE, ↓reduceIte]
      exact he
    · simp only [cpnOf, Option.elim, hok, ↓reduceIte]
      exact he
  · exfalso
    have hb : badId ∈ s.extra := hm badId (hcpn _ _ _ _ _ (by simp [cpnOf, hok]))
    obtain ⟨r, c', F, G, h1, -⟩ := hx badId hb
    simp [badId, mres, mstep] at h1

end SymPlGH.Decision.Even.Cert
