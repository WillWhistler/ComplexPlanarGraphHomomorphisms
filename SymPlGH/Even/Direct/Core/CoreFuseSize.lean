module

public import SymPlGH.Even.Direct.Core.CoreFuseLoop
public import SymPlGH.Even.Direct.FuseSize
public import SymPlGH.Even.Direct.Replay.ReplaySize
public import SymPlGH.Statement.ScalarLedgerBitBounds

/-!
# The steps of the fusion with ledgers stay polynomial

Lemmas 14.23 and 14.34 (Section 14): along the steps of the fusion with ledgers,
for every context and every start,
* the constructors of the maps grow as in the fusion (`rotPayL_size`, `tensorPayL_size`, `elimStepL_bound`,
  `eliminateL_bound`): every rotation adds `O(P)` constructors for `P` ports, every step `O(P²)`;
* every number written is at most a bound `B` of the context, the tables and the start (`NodeNums`): the addresses are
  read off the context, the labels and vacua off the tables;
* the ledgers of the scales have magnitudes at most doubling with every step, plus a multiple of the ports
  (`eliminateL_mag`), from the magnitudes of the ledgers of the tables (`ltMag`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation
open SymPlGH.Record SymPlGH.Record.Direct

variable (tab : FuseTables) {G : Type} [CommGroup G] {k : ℕ} (lt : ScaleLedgers G k) (c : FCtx)

/-! ## The constructors -/

/-- The optional identity with ledgers has one constructor. -/
theorem nodeCount_idOptL (o : Option ℕ) : (idOptL tab c o).nodeCount = 1 := by
  cases o <;> rfl

/-- The transition expression with ledgers has nineteen constructors. -/
theorem nodeCount_tauEL (e₀ x a b c' m c'' m' : ℕ) : (tauEL tab e₀ x a b c' m c'' m').nodeCount = 19 := by
  simp only [tauEL, nodeCount_bendOutE, nodeCount_bendInE, Expr.nodeCount, List.length_cons, List.length_nil]

/-- The optional transition with ledgers has at most nineteen constructors. -/
theorem nodeCount_tauOptL_le (x : ℕ) (o : Option ℕ) : (tauOptL tab c x o).nodeCount ≤ 19 := by
  cases o with
  | none => simp [tauOptL, Expr.nodeCount]
  | some ω =>
    simp only [tauOptL]
    split
    · simp [Expr.nodeCount]
    · simp only [nodeCount_tauEL, le_refl]

/-- The pair transition with ledgers has at most forty-three constructors. -/
theorem nodeCount_pairTransL_le (x : ℕ) (fb fa : Option ℕ) : (pairTransL tab c x fb fa).nodeCount ≤ 43 := by
  have h₁ := nodeCount_tauOptL_le tab c x fa
  have h₂ := nodeCount_tauOptL_le tab c x fb
  simp only [pairTransL, Expr.nodeCount, nodeCount_idOptL]
  omega

/-- The vacuum join expression with ledgers has at most thirteen constructors. -/
theorem nodeCount_vjoinEL_le (ω : ℕ) (o : Option ℕ) : (vjoinEL tab c ω o).nodeCount ≤ 13 := by
  cases o with
  | none => simp [vjoinEL, nodeCount_idOptL]
  | some ω₂ => simp only [vjoinEL, ReplayTable.nodeCount_currentSplitE, le_refl]

/-- The vacuum prepend expression with ledgers has at most thirty-seven constructors. -/
theorem nodeCount_vprependEL_le (o : Option ℕ) (s : Bool) (fb fa : Option ℕ) :
    (vprependEL tab c o s fb fa).nodeCount ≤ 37 := by
  cases o with
  | none => simp [vprependEL, Expr.nodeCount, nodeCount_idOptL]
  | some ω =>
      have h₁ := nodeCount_vjoinEL_le tab c ω fb
      have h₂ := nodeCount_vjoinEL_le tab c ω fa
      have h₃ := nodeCount_tauOptL_le tab c (flagAddrL tab c ω) fb
      cases s
      · simp only [vprependEL, Bool.false_eq_true, ↓reduceIte, Expr.nodeCount, nodeCount_idOptL]
        omega
      · simp only [vprependEL, ↓reduceIte, Expr.nodeCount, nodeCount_idOptL]
        omega

/-- The vacuum normal form expression of `l` has at most `40 l.length + 1` constructors. -/
theorem nodeCount_vnormEL_le : ∀ l : List (Option ℕ × Bool), (vnormEL tab c l).nodeCount ≤ 40 * l.length + 1
  | [] => by simp [vnormEL, Expr.nodeCount]
  | (o, s) :: fs => by
      have ih := nodeCount_vnormEL_le fs
      have hp := nodeCount_vprependEL_le tab c o s (vnormFL tab c fs).1 (vnormFL tab c fs).2
      simp only [vnormEL, Expr.nodeCount, nodeCount_idOptL, List.length_cons]
      omega

/-- There is at most one vacuum address. -/
theorem length_vacAddrsL_le (o : Option ℕ) : (vacAddrsL tab c o).length ≤ 1 := by
  cases o <;> simp [vacAddrsL]

/-- Rotating a payload adds at most two constructors per remaining port plus sixty-four. -/
theorem rotPayL_size (p : ℕ × Bool) (rest : List (ℕ × Bool)) (q : PayL G k) :
    (rotPayL tab lt c p rest q).1.nodeCount ≤ q.1.nodeCount + 2 * rest.length + 64 := by
  have h₁ := nodeCount_pairTransL_le tab c (c.pa (p.1, !p.2)) q.2.1 q.2.2.1
  have h₂ := length_vacAddrsL_le tab c (crossFL tab c (c.pa (p.1, !p.2)) q.2.1)
  have h₃ := length_vacAddrsL_le tab c (crossFL tab c (c.pa (p.1, !p.2)) q.2.2.1)
  simp only [rotPayL, nodeCount_rotPastE, List.length_append, List.length_map]
  omega

/-- The tensor of two payloads adds at most one hundred sixty-three constructors. -/
theorem tensorPayL_size (q₁ q₂ : PayL G k) :
    (tensorPayL tab lt c q₁ q₂).1.nodeCount ≤ q₁.1.nodeCount + q₂.1.nodeCount + 163 := by
  have h := nodeCount_vnormEL_le tab c [(q₁.2.1, true), (q₁.2.2.1, false), (q₂.2.1, true), (q₂.2.2.1, false)]
  simp only [List.length_cons, List.length_nil] at h
  simp only [tensorPayL, Expr.nodeCount]
  omega

/-- Capping a payload adds exactly two constructors per port on each side plus six. -/
theorem capPayL_size (q' : ℕ × Bool) (L R : List (ℕ × Bool)) (q : PayL G k) :
    (capPayL tab c q' L R q).1.nodeCount = q.1.nodeCount + 2 * L.length + 2 * R.length + 6 := by
  simp only [capPayL, nodeCount_capAtE, List.length_map]

/-- Rotating a node keeps its number of ports. -/
theorem rotKL_length (n : ℕ) (x : NodeL G k) : (rotKL tab lt c n x).1.length = x.1.length := by
  rw [rotKL_fst, List.length_rotate]

/-- Rotating a node `n` times adds at most `n` times a linear number of constructors. -/
theorem rotKL_size : ∀ (n : ℕ) (x : NodeL G k),
    (rotKL tab lt c n x).2.1.nodeCount ≤ x.2.1.nodeCount + n * (2 * x.1.length + 64)
  | 0, x => by simp [rotKL]
  | n + 1, ([], q) => by simp [rotKL]
  | n + 1, (p :: row, q) => by
      have ih := rotKL_size n (row ++ [p], rotPayL tab lt c p row q)
      have hr := rotPayL_size tab lt c p row q
      have hl : (row ++ [p]).length = row.length + 1 := by simp
      dsimp only at ih
      rw [hl] at ih
      show (rotKL tab lt c n (row ++ [p], rotPayL tab lt c p row q)).2.1.nodeCount ≤
        q.1.nodeCount + (n + 1) * (2 * (p :: row).length + 64)
      rw [List.length_cons]
      have e : (n + 1) * (2 * (row.length + 1) + 64) =
          n * (2 * (row.length + 1) + 64) + (2 * (row.length + 1) + 64) := Nat.succ_mul _ _
      omega

/-- Fusing two nodes does not increase the number of ports. -/
theorem fuseL_length (p : ℕ × Bool) (x y : NodeL G k) : (fuseL tab lt c p x y).1.length ≤ x.1.length + y.1.length := by
  simp only [fuseL, List.length_append, List.length_dropLast, List.length_tail, rotKL_length]
  omega

/-- Fusing two nodes adds a number of constructors quadratic in the ports. -/
theorem fuseL_size (p : ℕ × Bool) (x y : NodeL G k) :
    (fuseL tab lt c p x y).2.1.nodeCount ≤
      x.2.1.nodeCount + y.2.1.nodeCount + 300 * (x.1.length + y.1.length + 1) ^ 2 := by
  have kx : x.1.idxOf p ≤ x.1.length := List.idxOf_le_length
  have ky : y.1.idxOf (Direct.mate p) ≤ y.1.length := List.idxOf_le_length
  have rx := rotKL_size tab lt c (x.1.idxOf p) x
  have ry := rotKL_size tab lt c (y.1.idxOf (Direct.mate p) + 1) y
  have t := tensorPayL_size tab lt c (rotKL tab lt c (y.1.idxOf (Direct.mate p) + 1) y).2
    (rotKL tab lt c (x.1.idxOf p) x).2
  simp only [fuseL, capPayL_size, List.length_dropLast, List.length_tail, rotKL_length]
  set a := x.1.length
  set b := y.1.length
  have e₁ : x.1.idxOf p * (2 * a + 64) ≤ a * (2 * a + 64) := Nat.mul_le_mul_right _ kx
  have e₂ : (y.1.idxOf (Direct.mate p) + 1) * (2 * b + 64) ≤ (b + 1) * (2 * b + 64) :=
    Nat.mul_le_mul_right _ (by omega)
  have poly : a * (2 * a + 64) + (b + 1) * (2 * b + 64) + 2 * b + 2 * a + 169 ≤ 300 * (a + b + 1) ^ 2 := by
    nlinarith
  omega

/-- Capping a loop does not increase the number of ports. -/
theorem capLoopL_length (p : ℕ × Bool) (x : NodeL G k) : (capLoopL tab lt c p x).1.length ≤ x.1.length := by
  simp only [capLoopL, List.length_drop, rotKL_length]
  omega

/-- Capping a loop adds a number of constructors quadratic in the ports. -/
theorem capLoopL_size (p : ℕ × Bool) (x : NodeL G k) :
    (capLoopL tab lt c p x).2.1.nodeCount ≤ x.2.1.nodeCount + 300 * (x.1.length + 1) ^ 2 := by
  have kx : x.1.idxOf p ≤ x.1.length := List.idxOf_le_length
  have rx := rotKL_size tab lt c (x.1.idxOf p) x
  simp only [capLoopL, capPayL_size, List.length_drop, List.length_nil, rotKL_length]
  set a := x.1.length
  have e₁ : x.1.idxOf p * (2 * a + 64) ≤ a * (2 * a + 64) := Nat.mul_le_mul_right _ kx
  have poly : a * (2 * a + 64) + 2 * a + 6 ≤ 300 * (a + 1) ^ 2 := by nlinarith
  omega

/-- The ports of a list of nodes. -/
def lPorts (nodes : List (NodeL G k)) : ℕ := (nodes.map fun x => x.1.length).sum

/-- The constructors of the maps of a list of nodes. -/
def lSize (nodes : List (NodeL G k)) : ℕ := (nodes.map fun x => x.2.1.nodeCount).sum

/-- An elimination step does not increase the ports and adds a number of constructors quadratic in
them. -/
theorem elimStepL_bound (nodes : List (NodeL G k)) :
    lPorts (elimStepL tab lt c nodes) ≤ lPorts nodes ∧
      lSize (elimStepL tab lt c nodes) ≤ lSize nodes + 300 * (lPorts nodes + 1) ^ 2 ∧
      (elimStepL tab lt c nodes).length ≤ nodes.length := by
  unfold elimStepL
  split
  · rename_i p x y rest h
    obtain ⟨perm, -, -⟩ := fuseSplit_spec h
    have hp : lPorts nodes = x.1.length + y.1.length + lPorts rest := by
      simp only [lPorts]; rw [(perm.map _).sum_eq]; simp only [List.map_cons, List.sum_cons]; omega
    have hs : lSize nodes = x.2.1.nodeCount + y.2.1.nodeCount + lSize rest := by
      simp only [lSize]; rw [(perm.map _).sum_eq]; simp only [List.map_cons, List.sum_cons]; omega
    have hl : nodes.length = rest.length + 2 := by rw [perm.length_eq]; simp
    have fl := fuseL_length tab lt c p x y
    have fs := fuseL_size tab lt c p x y
    have mono : (x.1.length + y.1.length + 1) ^ 2 ≤ (lPorts nodes + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    refine ⟨?_, ?_, ?_⟩
    · simp only [lPorts, List.map_cons, List.sum_cons] at hp ⊢; omega
    · simp only [lSize, List.map_cons, List.sum_cons] at hs ⊢; omega
    · simp only [List.length_cons]; omega
  · split
    · rename_i p x rest h
      obtain ⟨perm, -, -⟩ := capSplit_spec h
      have hp : lPorts nodes = x.1.length + lPorts rest := by
        simp only [lPorts]; rw [(perm.map _).sum_eq]; simp only [List.map_cons, List.sum_cons]
      have hs : lSize nodes = x.2.1.nodeCount + lSize rest := by
        simp only [lSize]; rw [(perm.map _).sum_eq]; simp only [List.map_cons, List.sum_cons]
      have hl : nodes.length = rest.length + 1 := by rw [perm.length_eq]; simp
      have fl := capLoopL_length tab lt c p x
      have fs := capLoopL_size tab lt c p x
      have mono : (x.1.length + 1) ^ 2 ≤ (lPorts nodes + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      refine ⟨?_, ?_, ?_⟩
      · simp only [lPorts, List.map_cons, List.sum_cons] at hp ⊢; omega
      · simp only [lSize, List.map_cons, List.sum_cons] at hs ⊢; omega
      · simp only [List.length_cons]; omega
    · exact ⟨le_rfl, by omega, le_rfl⟩

/-- Elimination does not increase the ports and adds a number of constructors quadratic in them per
step. -/
theorem eliminateL_bound : ∀ (n : ℕ) (nodes : List (NodeL G k)),
    lPorts (eliminateL tab lt c n nodes) ≤ lPorts nodes ∧
      lSize (eliminateL tab lt c n nodes) ≤ lSize nodes + n * (300 * (lPorts nodes + 1) ^ 2) ∧
      (eliminateL tab lt c n nodes).length ≤ nodes.length
  | 0, nodes => by simp [eliminateL]
  | n + 1, nodes => by
      obtain ⟨p₁, s₁, l₁⟩ := elimStepL_bound tab lt c nodes
      obtain ⟨p₂, s₂, l₂⟩ := eliminateL_bound n (elimStepL tab lt c nodes)
      rw [eliminateL]
      have mono : 300 * (lPorts (elimStepL tab lt c nodes) + 1) ^ 2 ≤ 300 * (lPorts nodes + 1) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      have : n * (300 * (lPorts (elimStepL tab lt c nodes) + 1) ^ 2) ≤ n * (300 * (lPorts nodes + 1) ^ 2) :=
        Nat.mul_le_mul_left _ mono
      refine ⟨by omega, ?_, by omega⟩
      rw [Nat.succ_mul]
      omega

/-- Closing the nodes adds at most one hundred sixty-three constructors per node plus one. -/
theorem closeL_size : ∀ nodes : List (NodeL G k),
    (closeL tab lt c nodes).2.1.nodeCount ≤ lSize nodes + 163 * nodes.length + 1
  | [] => by simp [closeL, Expr.nodeCount]
  | x :: xs => by
      have ih := closeL_size xs
      have t := tensorPayL_size tab lt c x.2 (closeL tab lt c xs).2
      simp only [closeL, lSize, List.map_cons, List.sum_cons, List.length_cons] at ih t ⊢
      omega

/-- The row of the closed nodes is the concatenation of their rows. -/
theorem closeL_fst : ∀ nodes : List (NodeL G k), (closeL tab lt c nodes).1 = nodes.flatMap Prod.fst
  | [] => rfl
  | x :: xs => by
    rw [closeL, List.flatMap_cons, closeL_fst xs]

/-- The closed nodes have as many ports as the nodes. -/
theorem closeL_length (nodes : List (NodeL G k)) : (closeL tab lt c nodes).1.length = lPorts nodes := by
  rw [closeL_fst, List.length_flatMap]
  rfl

/-! ## The numbers -/

section Numbers

variable {B : ℕ}

/-- A composite of expressions with numbers below `B` has numbers below `B`. -/
theorem Expr.numbersBelow_comp (h5 : 5 ≤ B) {f g : Expr} (hf : f.NumbersBelow B) (hg : g.NumbersBelow B) :
    (Expr.comp f g).NumbersBelow B := by
  intro t ht
  simp only [Expr.serialize, List.mem_append, List.mem_singleton] at ht
  rcases ht with (ht | ht) | rfl
  · exact hf t ht
  · exact hg t ht
  · exact ⟨by dsimp only; omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-- A tensor of expressions with numbers below `B` has numbers below `B`. -/
theorem Expr.numbersBelow_tensor (h5 : 5 ≤ B) {f g : Expr} (hf : f.NumbersBelow B) (hg : g.NumbersBelow B) :
    (Expr.tensor f g).NumbersBelow B := by
  intro t ht
  simp only [Expr.serialize, List.mem_append, List.mem_singleton] at ht
  rcases ht with (ht | ht) | rfl
  · exact hf t ht
  · exact hg t ht
  · exact ⟨by dsimp only; omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-- An identity on an address at most `B` has numbers below `B`. -/
theorem Expr.numbersBelow_identity (h5 : 5 ≤ B) {w : ℕ} (hw : w ≤ B) : (Expr.identity w).NumbersBelow B := by
  intro t ht
  simp only [Expr.serialize, List.mem_singleton] at ht
  subst ht
  exact ⟨by dsimp only; omega, hw, Nat.zero_le _, Nat.zero_le _⟩

/-- A cup on an address at most `B` has numbers below `B`. -/
theorem Expr.numbersBelow_cup (h5 : 5 ≤ B) {w : ℕ} (hw : w ≤ B) : (Expr.cup w).NumbersBelow B := by
  intro t ht
  simp only [Expr.serialize, List.mem_singleton] at ht
  subst ht
  exact ⟨by dsimp only; omega, hw, Nat.zero_le _, Nat.zero_le _⟩

/-- A cap on an address at most `B` has numbers below `B`. -/
theorem Expr.numbersBelow_cap (h5 : 5 ≤ B) {w : ℕ} (hw : w ≤ B) : (Expr.cap w).NumbersBelow B := by
  intro t ht
  simp only [Expr.serialize, List.mem_singleton] at ht
  subst ht
  exact ⟨by dsimp only; omega, hw, Nat.zero_le _, Nat.zero_le _⟩

/-- A coupon with label and addresses at most `B` has numbers below `B`. -/
theorem Expr.numbersBelow_coupon {l s t : ℕ} (hl : l ≤ B) (hs : s ≤ B) (ht : t ≤ B) :
    (Expr.coupon l s t).NumbersBelow B := by
  intro u hu
  simp only [Expr.serialize, List.mem_singleton] at hu
  subst hu
  exact ⟨Nat.zero_le _, hl, hs, ht⟩

/-- Identity expressions on addresses at most `B` have numbers below `B`. -/
theorem numbersBelow_idsE (h5 : 5 ≤ B) {e₀ : ℕ} (h₀ : e₀ ≤ B) :
    ∀ as : List ℕ, (∀ a ∈ as, a ≤ B) → (idsE e₀ as).NumbersBelow B
  | [], _ => Expr.numbersBelow_identity h5 h₀
  | a :: as, h => Expr.numbersBelow_tensor h5 (Expr.numbersBelow_identity h5 (h a List.mem_cons_self))
      (numbersBelow_idsE h5 h₀ as fun b hb => h b (List.mem_cons_of_mem a hb))

/-- Rotating past with numbers at most `B` has numbers below `B`. -/
theorem numbersBelow_rotPastE (h5 : 5 ≤ B) {e₀ a a' : ℕ} {us rs : List ℕ} {T J : Expr} (h₀ : e₀ ≤ B) (ha : a ≤ B)
    (ha' : a' ≤ B) (hus : ∀ x ∈ us, x ≤ B) (hrs : ∀ x ∈ rs, x ≤ B) (hT : T.NumbersBelow B)
    (hJ : J.NumbersBelow B) : (rotPastE e₀ a a' us rs T J).NumbersBelow B := by
  have i₁ := Expr.numbersBelow_identity h5 ha
  have i₂ := Expr.numbersBelow_identity h5 ha'
  unfold rotPastE
  refine Expr.numbersBelow_comp h5 (Expr.numbersBelow_comp h5 (Expr.numbersBelow_comp h5
    (Expr.numbersBelow_tensor h5 (numbersBelow_idsE h5 h₀ us hus) (Expr.numbersBelow_cup h5 ha'))
    (Expr.numbersBelow_tensor h5 hT i₁)) (Expr.numbersBelow_tensor h5 i₂ (Expr.numbersBelow_tensor h5 hJ i₁)))
    (Expr.numbersBelow_tensor h5 (Expr.numbersBelow_cap h5 ha)
      (Expr.numbersBelow_tensor h5 (numbersBelow_idsE h5 h₀ rs hrs) i₁))

/-- Capping with numbers at most `B` has numbers below `B`. -/
theorem numbersBelow_capAtE (h5 : 5 ≤ B) {e₀ a' : ℕ} {ls rs : List ℕ} {J : Expr} (h₀ : e₀ ≤ B) (ha' : a' ≤ B)
    (hls : ∀ x ∈ ls, x ≤ B) (hrs : ∀ x ∈ rs, x ≤ B) (hJ : J.NumbersBelow B) :
    (capAtE e₀ a' ls rs J).NumbersBelow B :=
  Expr.numbersBelow_comp h5 hJ (Expr.numbersBelow_tensor h5 (numbersBelow_idsE h5 h₀ ls hls)
    (Expr.numbersBelow_tensor h5 (Expr.numbersBelow_cap h5 ha') (numbersBelow_idsE h5 h₀ rs hrs)))

/-- A bend with numbers at most `B` has numbers below `B`. -/
theorem numbersBelow_bendE (h5 : 5 ≤ B) {e₀ s₁ : ℕ} {is os : List ℕ} {β : Expr} (h₀ : e₀ ≤ B) (hs : s₁ ≤ B)
    (his : ∀ x ∈ is, x ≤ B) (hos : ∀ x ∈ os, x ≤ B) (hβ : β.NumbersBelow B) :
    (bendE e₀ s₁ is os β).NumbersBelow B :=
  Expr.numbersBelow_comp h5 (Expr.numbersBelow_tensor h5 (numbersBelow_idsE h5 h₀ is his) hβ)
    (Expr.numbersBelow_tensor h5 (Expr.numbersBelow_cap h5 hs) (numbersBelow_idsE h5 h₀ os hos))

/-- An input bend with numbers at most `B` has numbers below `B`. -/
theorem numbersBelow_bendInE (h5 : 5 ≤ B) {e₀ c' d : ℕ} {us : List ℕ} {g : Expr} (h₀ : e₀ ≤ B) (hc : c' ≤ B)
    (hd : d ≤ B) (hus : ∀ x ∈ us, x ≤ B) (hg : g.NumbersBelow B) : (bendInE e₀ c' d us g).NumbersBelow B :=
  Expr.numbersBelow_comp h5 (Expr.numbersBelow_tensor h5 (numbersBelow_idsE h5 h₀ us hus)
    (Expr.numbersBelow_cup h5 hc)) (Expr.numbersBelow_tensor h5 hg (Expr.numbersBelow_identity h5 hd))

/-- An output bend with numbers at most `B` has numbers below `B`. -/
theorem numbersBelow_bendOutE (h5 : 5 ≤ B) {e₀ c' d : ℕ} {vs : List ℕ} {f : Expr} (h₀ : e₀ ≤ B) (hc : c' ≤ B)
    (hd : d ≤ B) (hvs : ∀ x ∈ vs, x ≤ B) (hf : f.NumbersBelow B) : (bendOutE e₀ c' d vs f).NumbersBelow B :=
  Expr.numbersBelow_comp h5 (Expr.numbersBelow_tensor h5 (Expr.numbersBelow_identity h5 hd) hf)
    (Expr.numbersBelow_tensor h5 (Expr.numbersBelow_cap h5 hc) (numbersBelow_idsE h5 h₀ vs hvs))

/-- **The numbers a context and the tables write are at most `B`**: the length of the program with the atoms, the
addresses of the words of the keys, the addresses of the ribbons, the transport label, the labels of the adjoint
products and the vacua of the currents. -/
structure CtxNums (B : ℕ) (c : FCtx) : Prop where
  five : 5 ≤ B
  len : c.1 + tab.vacLetters.length ≤ B
  addrs : ∀ a ∈ c.2.2.1, a ≤ B
  ribs : ∀ r ∈ c.2.2.2.2.2.1, r.2 ≤ B
  label : tab.transportLabel ≤ B
  prodA : ∀ r ∈ tab.productAdjoint, r.2 ≤ B
  vacs : ∀ r ∈ tab.vacuumOf, r.2 ≤ B

variable {tab c}

/-- A lookup with default zero in a table of values at most `B` is at most `B`. -/
theorem lookup_getD_le {α : Type} [BEq α] [LawfulBEq α] {l : List (α × ℕ)} {a : α} (h : ∀ r ∈ l, r.2 ≤ B) :
    (l.lookup a).getD 0 ≤ B := by
  cases hl : l.lookup a with
  | none => exact Nat.zero_le _
  | some v => exact h _ (mem_of_lookup_eq_some hl)

/-- Under the context bound, key addresses are at most `B`. -/
theorem CtxNums.keyAddr_le (hc : CtxNums tab B c) (kc : KeyCode) : c.keyAddr kc ≤ B :=
  getD_le_of_forall hc.addrs _

/-- Under the context bound, ribbon addresses are at most `B`. -/
theorem CtxNums.address_le (hc : CtxNums tab B c) (e : ℕ) : c.address e ≤ B :=
  lookup_getD_le hc.ribs

/-- Under the context bound, port addresses are at most `B`. -/
theorem CtxNums.pa_le (hc : CtxNums tab B c) (q : ℕ × Bool) : c.pa q ≤ B := by
  unfold FCtx.pa FCtx.crossAddr
  split_ifs
  · exact hc.keyAddr_le _
  · exact hc.address_le _

/-- Under the context bound, the base address is at most `B`. -/
theorem CtxNums.e₀_le (hc : CtxNums tab B c) : (addrsL tab c).e₀ ≤ B := by
  have := hc.len
  show c.1 ≤ B
  omega

/-- Under the context bound, letter addresses are at most `B`. -/
theorem CtxNums.letter_le (hc : CtxNums tab B c) (M : ℕ) (b : Bool) : (addrsL tab c).letter M b ≤ B := by
  show (if b then c.keyAddr (0, atomAddr c.1 tab.vacLetters M, 0, 0) else atomAddr c.1 tab.vacLetters M) ≤ B
  split_ifs
  · exact hc.keyAddr_le _
  · have := hc.len
    unfold atomAddr
    split_ifs with hM
    · have := List.idxOf_lt_length_iff.mpr hM
      omega
    · omega

/-- Under the context bound, transport cut addresses are at most `B`. -/
theorem CtxNums.transCut_le (hc : CtxNums tab B c) (x M : ℕ) : (addrsL tab c).transCut x M ≤ B :=
  hc.keyAddr_le _

/-- Under the context bound, transport word addresses are at most `B`. -/
theorem CtxNums.transWord_le (hc : CtxNums tab B c) (x M : ℕ) : (addrsL tab c).transWord x M ≤ B :=
  hc.keyAddr_le _

/-- Under the context bound, product word addresses are at most `B`. -/
theorem CtxNums.prodWord_le (hc : CtxNums tab B c) (L R : ℕ) : (addrsL tab c).prodWord L R ≤ B :=
  hc.keyAddr_le _

/-- Under the context bound, table vacua are at most `B`. -/
theorem CtxNums.vacOf_le (hc : CtxNums tab B c) (M : ℕ) : tab.vacOf M ≤ B := lookup_getD_le hc.vacs

/-- Under the context bound, product adjoints are at most `B`. -/
theorem CtxNums.prodA_le (hc : CtxNums tab B c) (L R : ℕ) : tab.prodA L R ≤ B := lookup_getD_le hc.prodA

/-- An optional number at most `B`. -/
abbrev OptLe (B : ℕ) (o : Option ℕ) : Prop := ∀ ω, o = some ω → ω ≤ B

/-- The empty option is within every bound. -/
theorem optLe_none : OptLe B none := fun _ h => by cases h

/-- Under the context bound, the crossing factor stays bounded. -/
theorem CtxNums.crossFL_le (hc : CtxNums tab B c) (x : ℕ) {o : Option ℕ} (ho : OptLe B o) :
    OptLe B (crossFL tab c x o) := by
  unfold crossFL
  split
  · exact ho
  intro ω h
  cases o with
  | none => cases h
  | some ω' =>
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact hc.vacOf_le _

/-- Under the context bound, the vacuum join factor stays bounded. -/
theorem CtxNums.vjoinFL_le (hc : CtxNums tab B c) {ω : ℕ} (hω : ω ≤ B) (o : Option ℕ) :
    OptLe B (vjoinFL tab ω o) := by
  intro ω' h
  cases o with
  | none =>
    simp only [vjoinFL, Option.some.injEq] at h
    subst h; exact hω
  | some ω₂ =>
    simp only [vjoinFL, Option.some.injEq] at h
    subst h; exact hc.vacOf_le _

/-- Under the context bound, the optional identity has numbers below `B`. -/
theorem CtxNums.idOptL_nums (hc : CtxNums tab B c) (o : Option ℕ) : (idOptL tab c o).NumbersBelow B := by
  cases o with
  | none => exact Expr.numbersBelow_identity hc.five hc.e₀_le
  | some ω => exact Expr.numbersBelow_identity hc.five (hc.letter_le _ _)

/-- Under the context bound, the optional transition has numbers below `B`. -/
theorem CtxNums.tauOptL_nums (hc : CtxNums tab B c) {x : ℕ} (hx : x ≤ B) (o : Option ℕ) :
    (tauOptL tab c x o).NumbersBelow B := by
  cases o with
  | none => exact Expr.numbersBelow_identity hc.five hx
  | some ω =>
    have h5 := hc.five
    simp only [tauOptL]
    split
    · exact Expr.numbersBelow_identity h5 (hc.letter_le _ _)
    simp only [tauEL]
    refine numbersBelow_bendOutE h5 hc.e₀_le (hc.letter_le _ _) (hc.letter_le _ _) ?_
      (numbersBelow_bendInE h5 hc.e₀_le (hc.letter_le _ _) (hc.letter_le _ _) ?_
        (Expr.numbersBelow_coupon hc.label (hc.transCut_le _ _) (hc.transWord_le _ _)))
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hx
      · exact hc.letter_le _ _
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy; exact hx

/-- Under the context bound, the pair transition has numbers below `B`. -/
theorem CtxNums.pairTransL_nums (hc : CtxNums tab B c) {x : ℕ} (hx : x ≤ B) (fb fa : Option ℕ) :
    (pairTransL tab c x fb fa).NumbersBelow B :=
  Expr.numbersBelow_comp hc.five (Expr.numbersBelow_tensor hc.five (hc.idOptL_nums _) (hc.tauOptL_nums hx _))
    (Expr.numbersBelow_tensor hc.five (hc.tauOptL_nums hx _) (hc.idOptL_nums _))

/-- Under the context bound, the vacuum addresses are at most `B`. -/
theorem CtxNums.vacAddrsL_le (hc : CtxNums tab B c) (o : Option ℕ) : ∀ a ∈ vacAddrsL tab c o, a ≤ B := by
  intro a ha
  cases o with
  | none => cases ha
  | some ω =>
    simp only [vacAddrsL, List.mem_singleton] at ha
    subst ha; exact hc.letter_le _ _

/-- Under the context bound, the vacuum join expression has numbers below `B`. -/
theorem CtxNums.vjoinEL_nums (hc : CtxNums tab B c) (ω : ℕ) (o : Option ℕ) : (vjoinEL tab c ω o).NumbersBelow B := by
  cases o with
  | none =>
    simp only [vjoinEL]
    exact hc.idOptL_nums _
  | some ω₂ =>
    have h5 := hc.five
    simp only [vjoinEL, ReplayTable.currentSplitE]
    refine numbersBelow_bendE h5 hc.e₀_le (hc.letter_le _ _) ?_ ?_
      (Expr.numbersBelow_coupon (hc.prodA_le _ _) hc.e₀_le (hc.prodWord_le _ _))
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy; exact hc.letter_le _ _
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> exact hc.letter_le _ _

/-- Under the context bound, the flag address is at most `B`. -/
theorem CtxNums.flagAddrL_le (hc : CtxNums tab B c) (ω : ℕ) : flagAddrL tab c ω ≤ B := hc.letter_le _ _

/-- Under the context bound, the vacuum prepend expression has numbers below `B`. -/
theorem CtxNums.vprependEL_nums (hc : CtxNums tab B c) (o : Option ℕ) (s : Bool) (fb fa : Option ℕ) :
    (vprependEL tab c o s fb fa).NumbersBelow B := by
  have h5 := hc.five
  cases o with
  | none => exact Expr.numbersBelow_tensor h5 (hc.idOptL_nums _) (hc.idOptL_nums _)
  | some ω =>
    cases s
    · exact Expr.numbersBelow_comp h5 (Expr.numbersBelow_tensor h5 (hc.idOptL_nums _) (hc.vjoinEL_nums _ _))
        (Expr.numbersBelow_tensor h5 (hc.tauOptL_nums (hc.flagAddrL_le ω) _) (hc.idOptL_nums _))
    · exact Expr.numbersBelow_tensor h5 (hc.vjoinEL_nums _ _) (hc.idOptL_nums _)

/-- Under the context bound, the vacuum prepend factors stay bounded. -/
theorem CtxNums.vprependFL_le (hc : CtxNums tab B c) {o : Option ℕ} (ho : OptLe B o) (s : Bool) {fb fa : Option ℕ}
    (hb : OptLe B fb) (ha : OptLe B fa) :
    OptLe B (vprependFL tab c o s fb fa).1 ∧ OptLe B (vprependFL tab c o s fb fa).2 := by
  cases o with
  | none => exact ⟨hb, ha⟩
  | some ω =>
    cases s
    · exact ⟨hc.crossFL_le _ hb, hc.vjoinFL_le (ho ω rfl) _⟩
    · exact ⟨hc.vjoinFL_le (ho ω rfl) _, ha⟩

/-- Under the context bound, the vacuum normal form factors stay bounded. -/
theorem CtxNums.vnormFL_le (hc : CtxNums tab B c) : ∀ fs : List (Option ℕ × Bool), (∀ f ∈ fs, OptLe B f.1) →
    OptLe B (vnormFL tab c fs).1 ∧ OptLe B (vnormFL tab c fs).2
  | [], _ => ⟨optLe_none, optLe_none⟩
  | (o, s) :: fs, h => by
    have ih := hc.vnormFL_le fs fun f hf => h f (List.mem_cons_of_mem _ hf)
    exact hc.vprependFL_le (h (o, s) List.mem_cons_self) s ih.1 ih.2

/-- Under the context bound, the vacuum normal form expression has numbers below `B`. -/
theorem CtxNums.vnormEL_nums (hc : CtxNums tab B c) : ∀ fs : List (Option ℕ × Bool),
    (vnormEL tab c fs).NumbersBelow B
  | [] => Expr.numbersBelow_identity hc.five hc.e₀_le
  | (o, s) :: fs => Expr.numbersBelow_comp hc.five (hc.vprependEL_nums o s _ _)
      (Expr.numbersBelow_tensor hc.five (hc.idOptL_nums _) (hc.vnormEL_nums fs))

/-- **The numbers of a payload are at most `B`**: its map, its factors. -/
abbrev PayNums (B : ℕ) (q : PayL G k) : Prop := q.1.NumbersBelow B ∧ OptLe B q.2.1 ∧ OptLe B q.2.2.1

/-- **The numbers of a node are at most `B`**: its ports and its payload. -/
abbrev NodeNums (B : ℕ) (x : NodeL G k) : Prop := (∀ p ∈ x.1, p.1 ≤ B) ∧ PayNums B x.2

/-- Under the context bound, rotating a payload keeps its numbers below `B`. -/
theorem CtxNums.rotPayL_nums (hc : CtxNums tab B c) (p : ℕ × Bool) (rest : List (ℕ × Bool)) {q : PayL G k}
    (h : PayNums B q) : PayNums B (rotPayL tab lt c p rest q) := by
  obtain ⟨hm, hb, ha⟩ := h
  refine ⟨numbersBelow_rotPastE hc.five hc.e₀_le (hc.pa_le _) (hc.pa_le _) ?_ ?_
    (hc.pairTransL_nums (hc.pa_le _) _ _) hm, hc.crossFL_le _ hb, hc.crossFL_le _ ha⟩
  · intro a ha'
    rcases List.mem_append.mp ha' with h' | h'
    · exact hc.vacAddrsL_le _ a h'
    · exact hc.vacAddrsL_le _ a h'
  · intro a ha'
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha'
    exact hc.pa_le _

/-- Under the context bound, the tensor of payloads keeps their numbers below `B`. -/
theorem CtxNums.tensorPayL_nums (hc : CtxNums tab B c) {q₁ q₂ : PayL G k} (h₁ : PayNums B q₁)
    (h₂ : PayNums B q₂) : PayNums B (tensorPayL tab lt c q₁ q₂) := by
  have hf := hc.vnormFL_le [(q₁.2.1, true), (q₁.2.2.1, false), (q₂.2.1, true), (q₂.2.2.1, false)] (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact h₁.2.1
    · exact h₁.2.2
    · exact h₂.2.1
    · exact h₂.2.2)
  exact ⟨Expr.numbersBelow_comp hc.five (hc.vnormEL_nums _) (Expr.numbersBelow_tensor hc.five h₁.1 h₂.1), hf.1,
    hf.2⟩

/-- Under the context bound, capping a payload keeps its numbers below `B`. -/
theorem CtxNums.capPayL_nums (hc : CtxNums tab B c) (q' : ℕ × Bool) (L R : List (ℕ × Bool)) {q : PayL G k}
    (h : PayNums B q) : PayNums B (capPayL tab c q' L R q) := by
  refine ⟨numbersBelow_capAtE hc.five hc.e₀_le (hc.pa_le _) ?_ ?_ h.1, h.2.1, h.2.2⟩
  · intro a ha
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha
    exact hc.pa_le _
  · intro a ha
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha
    exact hc.pa_le _

/-- Under the context bound, rotation keeps the numbers of a node below `B`. -/
theorem CtxNums.rotKL_nums (hc : CtxNums tab B c) : ∀ (n : ℕ) (x : NodeL G k), NodeNums B x →
    NodeNums B (rotKL tab lt c n x)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | n + 1, (p :: row, q), h => by
    rw [rotKL]
    refine hc.rotKL_nums n _ ⟨fun r hr => ?_, hc.rotPayL_nums lt p row h.2⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact h.1 r (List.mem_cons_of_mem _ hr)
    · rw [List.mem_singleton.mp hr]; exact h.1 p List.mem_cons_self

/-- Under the context bound, fusion keeps the numbers of the nodes below `B`. -/
theorem CtxNums.fuseL_nums (hc : CtxNums tab B c) (p : ℕ × Bool) {x y : NodeL G k} (hx : NodeNums B x)
    (hy : NodeNums B y) : NodeNums B (fuseL tab lt c p x y) := by
  have hx' := hc.rotKL_nums lt (x.1.idxOf p) x hx
  have hy' := hc.rotKL_nums lt (y.1.idxOf (Direct.mate p) + 1) y hy
  refine ⟨fun r hr => ?_, hc.capPayL_nums _ _ _ (hc.tensorPayL_nums lt hy'.2 hx'.2)⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact hy'.1 r (List.dropLast_subset _ hr)
  · exact hx'.1 r (List.tail_subset _ hr)

/-- Under the context bound, capping a loop keeps the numbers below `B`. -/
theorem CtxNums.capLoopL_nums (hc : CtxNums tab B c) (p : ℕ × Bool) {x : NodeL G k} (hx : NodeNums B x) :
    NodeNums B (capLoopL tab lt c p x) := by
  have hx' := hc.rotKL_nums lt (x.1.idxOf p) x hx
  exact ⟨fun r hr => hx'.1 r (List.drop_subset _ _ hr), hc.capPayL_nums _ _ _ hx'.2⟩

/-- Under the context bound, an elimination step keeps the numbers below `B`. -/
theorem CtxNums.elimStepL_nums (hc : CtxNums tab B c) {nodes : List (NodeL G k)} (h : ∀ x ∈ nodes, NodeNums B x) :
    ∀ x ∈ elimStepL tab lt c nodes, NodeNums B x := by
  unfold elimStepL
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p, x, y, rest⟩ := q
    obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hc.fuseL_nums lt p (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
    cases hcs : capSplit nodes with
    | some q =>
      obtain ⟨p, x, rest⟩ := q
      obtain ⟨perm, -, -⟩ := capSplit_spec hcs
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hc.capLoopL_nums lt p (h x (perm.symm.subset List.mem_cons_self))
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    | none => exact h

/-- Under the context bound, elimination keeps the numbers below `B`. -/
theorem CtxNums.eliminateL_nums (hc : CtxNums tab B c) : ∀ (n : ℕ) (nodes : List (NodeL G k)),
    (∀ x ∈ nodes, NodeNums B x) → ∀ x ∈ eliminateL tab lt c n nodes, NodeNums B x
  | 0, _, h => h
  | n + 1, _, h => hc.eliminateL_nums n _ (hc.elimStepL_nums lt h)

/-- Under the context bound, closing the nodes keeps the numbers below `B`. -/
theorem CtxNums.closeL_nums (hc : CtxNums tab B c) : ∀ nodes : List (NodeL G k), (∀ x ∈ nodes, NodeNums B x) →
    NodeNums B (closeL tab lt c nodes)
  | [], _ => ⟨fun _ h => absurd h List.not_mem_nil, Expr.numbersBelow_identity hc.five hc.e₀_le, optLe_none,
      optLe_none⟩
  | x :: xs, h => by
    have ih := hc.closeL_nums xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    refine ⟨fun r hr => ?_, hc.tensorPayL_nums lt hx.2 ih.2⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact hx.1 r hr
    · exact ih.1 r hr

end Numbers

/-! ## The ledgers -/

section Ledgers

/-- A bound of the magnitudes of the ledgers of the tables. -/
def ltMag : ℕ := (lt.strand.map fun r => ledgerMagnitude r.2).sum + (lt.adjoint.map fun r => ledgerMagnitude r.2).sum

/-- The magnitude of an inverse ledger is at most that of the ledger. -/
theorem ledgerMagnitude_inv_le (a : ScalarLedger G k) : ledgerMagnitude a⁻¹ ≤ ledgerMagnitude a := by
  have h := ledgerMagnitude_div 1 a
  rwa [one_div, ledgerMagnitude_one, zero_add] at h

/-- The magnitude of a looked-up ledger is at most the sum of the magnitudes in the table. -/
theorem mag_lookup_le {Kt : Type} [BEq Kt] [LawfulBEq Kt] (l : List (Kt × ScalarLedger G k)) (a : Kt) :
    ledgerMagnitude ((l.lookup a).getD 1) ≤ (l.map fun r => ledgerMagnitude r.2).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨p1, p2⟩ := p
    simp only [List.map_cons, List.sum_cons]
    by_cases e : a = p1
    · subst e
      simp [List.lookup]
    · have hb : (a == p1) = false := beq_false_of_ne e
      simp only [List.lookup, hb]
      omega

/-- The magnitude of a strand ledger is at most the ledger magnitude of the tables. -/
theorem strandOf_mag (s : Bool) (M : ℕ) : ledgerMagnitude (lt.strandOf s M) ≤ ltMag lt := by
  have := mag_lookup_le lt.strand (s, M)
  unfold ScaleLedgers.strandOf ltMag
  omega

/-- The magnitude of an adjoint ledger is at most the ledger magnitude of the tables. -/
theorem adjointOf_mag (L R : ℕ) : ledgerMagnitude (lt.adjointOf L R) ≤ ltMag lt := by
  have := mag_lookup_le lt.adjoint (L, R)
  unfold ScaleLedgers.adjointOf ltMag
  omega

/-- The magnitude of a transition ledger is at most twice the ledger magnitude of the tables. -/
theorem tauL_mag (x : ℕ) (o : Option ℕ) : ledgerMagnitude (tauL tab lt c x o) ≤ 2 * ltMag lt := by
  cases o with
  | none => simp [tauL]
  | some ω =>
    simp only [tauL]
    split
    · simp
    refine (ledgerMagnitude_inv_le _).trans ((ledgerMagnitude_mul _ _).trans ?_)
    have h₁ := strandOf_mag lt (vacShore tab ω) (tab.letterOf ω)
    have h₂ := (ledgerMagnitude_inv_le (lt.strandOf (vacShore tab ω) (c.tr tab (c.entryOf x) (tab.letterOf ω)))).trans
      (strandOf_mag lt _ _)
    omega

/-- The magnitude of a vacuum join ledger is at most the ledger magnitude of the tables. -/
theorem vjoinLL_mag (ω : ℕ) (o : Option ℕ) : ledgerMagnitude (vjoinLL tab lt ω o) ≤ ltMag lt := by
  cases o with
  | none => simp [vjoinLL]
  | some ω₂ => exact adjointOf_mag lt _ _

/-- The magnitude of a vacuum prepend ledger is at most three times the ledger magnitude of the
tables. -/
theorem vprependLL_mag (o : Option ℕ) (s : Bool) (fb fa : Option ℕ) :
    ledgerMagnitude (vprependLL tab lt c o s fb fa) ≤ 3 * ltMag lt := by
  cases o with
  | none => simp [vprependLL]
  | some ω =>
    cases s
    · simp only [vprependLL, Bool.false_eq_true, ↓reduceIte]
      have h₁ := tauL_mag tab lt c (flagAddrL tab c ω) fb
      have h₂ := vjoinLL_mag tab lt ω fa
      have := ledgerMagnitude_mul (tauL tab lt c (flagAddrL tab c ω) fb) (vjoinLL tab lt ω fa)
      omega
    · simp only [vprependLL, ↓reduceIte]
      have := vjoinLL_mag tab lt ω fb
      omega

/-- The magnitude of the vacuum normal form ledger is linear in the number of factors. -/
theorem vnormLL_mag : ∀ fs : List (Option ℕ × Bool), ledgerMagnitude (vnormLL tab lt c fs) ≤ 3 * ltMag lt * fs.length
  | [] => by simp [vnormLL]
  | (o, s) :: fs => by
    have ih := vnormLL_mag fs
    have hp := vprependLL_mag tab lt c o s (vnormFL tab c fs).1 (vnormFL tab c fs).2
    have hm := ledgerMagnitude_mul (vprependLL tab lt c o s (vnormFL tab c fs).1 (vnormFL tab c fs).2)
      (vnormLL tab lt c fs)
    simp only [vnormLL, List.length_cons]
    rw [Nat.mul_succ]
    omega

/-- Rotating a payload adds at most four times the ledger magnitude of the tables. -/
theorem rotPayL_mag (p : ℕ × Bool) (rest : List (ℕ × Bool)) (q : PayL G k) :
    ledgerMagnitude (rotPayL tab lt c p rest q).2.2.2 ≤ ledgerMagnitude q.2.2.2 + 4 * ltMag lt := by
  simp only [rotPayL]
  have h₁ := tauL_mag tab lt c (c.pa (p.1, !p.2)) q.2.1
  have h₂ := tauL_mag tab lt c (c.pa (p.1, !p.2)) q.2.2.1
  have m₁ := ledgerMagnitude_mul q.2.2.2 (tauL tab lt c (c.pa (p.1, !p.2)) q.2.1 *
    tauL tab lt c (c.pa (p.1, !p.2)) q.2.2.1)⁻¹
  have m₂ := ledgerMagnitude_inv_le (tauL tab lt c (c.pa (p.1, !p.2)) q.2.1 *
    tauL tab lt c (c.pa (p.1, !p.2)) q.2.2.1)
  have m₃ := ledgerMagnitude_mul (tauL tab lt c (c.pa (p.1, !p.2)) q.2.1) (tauL tab lt c (c.pa (p.1, !p.2)) q.2.2.1)
  omega

/-- The tensor of payloads adds at most twelve times the ledger magnitude of the tables. -/
theorem tensorPayL_mag (q₁ q₂ : PayL G k) :
    ledgerMagnitude (tensorPayL tab lt c q₁ q₂).2.2.2 ≤
      ledgerMagnitude q₁.2.2.2 + ledgerMagnitude q₂.2.2.2 + 12 * ltMag lt := by
  simp only [tensorPayL]
  have hv := vnormLL_mag tab lt c [(q₁.2.1, true), (q₁.2.2.1, false), (q₂.2.1, true), (q₂.2.2.1, false)]
  simp only [List.length_cons, List.length_nil] at hv
  have m₁ := ledgerMagnitude_mul (q₁.2.2.2 * q₂.2.2.2)
    (vnormLL tab lt c [(q₁.2.1, true), (q₁.2.2.1, false), (q₂.2.1, true), (q₂.2.2.1, false)])⁻¹
  have m₂ := ledgerMagnitude_mul q₁.2.2.2 q₂.2.2.2
  have m₃ := ledgerMagnitude_inv_le
    (vnormLL tab lt c [(q₁.2.1, true), (q₁.2.2.1, false), (q₂.2.1, true), (q₂.2.2.1, false)])
  omega

/-- Rotating `n` times adds at most `4 n` times the ledger magnitude of the tables. -/
theorem rotKL_mag : ∀ (n : ℕ) (x : NodeL G k),
    ledgerMagnitude (rotKL tab lt c n x).2.2.2.2 ≤ ledgerMagnitude x.2.2.2.2 + 4 * ltMag lt * n
  | 0, x => by simp [rotKL]
  | n + 1, ([], q) => by simp [rotKL]
  | n + 1, (p :: row, q) => by
      have ih := rotKL_mag n (row ++ [p], rotPayL tab lt c p row q)
      have hr := rotPayL_mag tab lt c p row q
      show ledgerMagnitude (rotKL tab lt c n (row ++ [p], rotPayL tab lt c p row q)).2.2.2.2 ≤
        ledgerMagnitude q.2.2.2 + 4 * ltMag lt * (n + 1)
      dsimp only at ih
      rw [Nat.mul_succ]
      omega

/-- The growth of the magnitude in one step of the elimination of nodes with at most `P` ports. -/
def stepMag (P : ℕ) : ℕ := 4 * ltMag lt * (2 * P + 1) + 12 * ltMag lt

/-- Fusing two nodes with magnitudes at most `A` gives magnitude at most `2 A` plus the step
magnitude. -/
theorem fuseL_mag (p : ℕ × Bool) (x y : NodeL G k) {A P : ℕ} (hx : ledgerMagnitude x.2.2.2.2 ≤ A)
    (hy : ledgerMagnitude y.2.2.2.2 ≤ A) (px : x.1.length ≤ P) (py : y.1.length ≤ P) :
    ledgerMagnitude (fuseL tab lt c p x y).2.2.2.2 ≤ 2 * A + stepMag lt P := by
  have kx : x.1.idxOf p ≤ x.1.length := List.idxOf_le_length
  have ky : y.1.idxOf (Direct.mate p) ≤ y.1.length := List.idxOf_le_length
  have rx := rotKL_mag tab lt c (x.1.idxOf p) x
  have ry := rotKL_mag tab lt c (y.1.idxOf (Direct.mate p) + 1) y
  have t := tensorPayL_mag tab lt c (rotKL tab lt c (y.1.idxOf (Direct.mate p) + 1) y).2
    (rotKL tab lt c (x.1.idxOf p) x).2
  have e₁ : 4 * ltMag lt * x.1.idxOf p ≤ 4 * ltMag lt * P := Nat.mul_le_mul_left _ (by omega)
  have e₂ : 4 * ltMag lt * (y.1.idxOf (Direct.mate p) + 1) ≤ 4 * ltMag lt * (P + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have e₃ : 4 * ltMag lt * (2 * P + 1) = 4 * ltMag lt * P + 4 * ltMag lt * (P + 1) := by ring
  simp only [fuseL, capPayL]
  unfold stepMag
  omega

/-- Capping a loop on a node of magnitude at most `A` gives magnitude at most `2 A` plus the step
magnitude. -/
theorem capLoopL_mag (p : ℕ × Bool) (x : NodeL G k) {A P : ℕ} (hx : ledgerMagnitude x.2.2.2.2 ≤ A)
    (px : x.1.length ≤ P) : ledgerMagnitude (capLoopL tab lt c p x).2.2.2.2 ≤ 2 * A + stepMag lt P := by
  have kx : x.1.idxOf p ≤ x.1.length := List.idxOf_le_length
  have rx := rotKL_mag tab lt c (x.1.idxOf p) x
  have e₁ : 4 * ltMag lt * x.1.idxOf p ≤ 4 * ltMag lt * (2 * P + 1) := Nat.mul_le_mul_left _ (by omega)
  simp only [capLoopL, capPayL]
  unfold stepMag
  omega

/-- An elimination step at most doubles the magnitudes and adds the step magnitude. -/
theorem elimStepL_mag {nodes : List (NodeL G k)} {A : ℕ} (h : ∀ x ∈ nodes, ledgerMagnitude x.2.2.2.2 ≤ A) :
    ∀ x ∈ elimStepL tab lt c nodes, ledgerMagnitude x.2.2.2.2 ≤ 2 * A + stepMag lt (lPorts nodes) := by
  have len : ∀ x ∈ nodes, x.1.length ≤ lPorts nodes := fun x hx =>
    List.le_sum_of_mem (List.mem_map_of_mem (f := fun x : NodeL G k => x.1.length) hx)
  unfold elimStepL
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p, x, y, rest⟩ := q
    obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    have hx := perm.symm.subset (List.mem_cons_self (a := x) (l := y :: rest))
    have hy := perm.symm.subset (List.mem_cons_of_mem x (List.mem_cons_self (a := y) (l := rest)))
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact fuseL_mag tab lt c p x y (h x hx) (h y hy) (len x hx) (len y hy)
    · have := h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
      omega
  | none =>
    cases hcs : capSplit nodes with
    | some q =>
      obtain ⟨p, x, rest⟩ := q
      obtain ⟨perm, -, -⟩ := capSplit_spec hcs
      have hx := perm.symm.subset (List.mem_cons_self (a := x) (l := rest))
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact capLoopL_mag tab lt c p x (h x hx) (len x hx)
      · have := h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
        omega
    | none =>
      intro z hz
      have := h z hz
      omega

/-- The step magnitude is monotone in the number of ports. -/
theorem stepMag_mono {P P' : ℕ} (h : P ≤ P') : stepMag lt P ≤ stepMag lt P' := by
  unfold stepMag
  have : 4 * ltMag lt * (2 * P + 1) ≤ 4 * ltMag lt * (2 * P' + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **The magnitudes of the ledgers along the elimination** at most double with every step, plus the growth of a step
for at most `P` ports. -/
theorem eliminateL_mag (P : ℕ) : ∀ (n : ℕ) (nodes : List (NodeL G k)) (A : ℕ), lPorts nodes ≤ P →
    (∀ x ∈ nodes, ledgerMagnitude x.2.2.2.2 ≤ A) →
      ∀ x ∈ eliminateL tab lt c n nodes, ledgerMagnitude x.2.2.2.2 + stepMag lt P ≤ 2 ^ n * (A + stepMag lt P)
  | 0, nodes, A, _, h => fun x hx => by
    simp only [eliminateL] at hx
    have := h x hx
    simp only [pow_zero, one_mul]
    omega
  | n + 1, nodes, A, hP, h => fun x hx => by
    rw [eliminateL] at hx
    have step := elimStepL_mag tab lt c h
    have mono := stepMag_mono lt hP
    have step' : ∀ y ∈ elimStepL tab lt c nodes, ledgerMagnitude y.2.2.2.2 ≤ 2 * A + stepMag lt P := fun y hy => by
      have := step y hy
      omega
    have hP' : lPorts (elimStepL tab lt c nodes) ≤ P := le_trans (elimStepL_bound tab lt c nodes).1 hP
    have ih := eliminateL_mag P n (elimStepL tab lt c nodes) (2 * A + stepMag lt P) hP' step' x hx
    have e : 2 ^ (n + 1) * (A + stepMag lt P) = 2 ^ n * (2 * A + stepMag lt P + stepMag lt P) := by ring
    rw [e]
    exact ih

/-- Closing nodes of magnitude at most `A` gives magnitude at most a multiple of `A` plus a linear
term. -/
theorem closeL_mag : ∀ (nodes : List (NodeL G k)) (A : ℕ), (∀ x ∈ nodes, ledgerMagnitude x.2.2.2.2 ≤ A) →
    ledgerMagnitude (closeL tab lt c nodes).2.2.2.2 ≤ nodes.length * (A + 12 * ltMag lt)
  | [], _, _ => by simp [closeL]
  | x :: xs, A, h => by
    have ih := closeL_mag xs A fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    have t := tensorPayL_mag tab lt c x.2 (closeL tab lt c xs).2
    simp only [closeL, List.length_cons]
    rw [Nat.succ_mul]
    omega

end Ledgers

end SymPlGH.Record.Direct.CoreProg
