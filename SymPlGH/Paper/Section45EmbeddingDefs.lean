module

public import SymPlGH.Paper.Section45EmbeddingSearch
public import SymPlGH.Paper.Section45EmbeddingEigen
public import SymPlGH.Paper.EmbeddingOfList
public import SymPlGH.Algorithm.PrimrecFactorial

/-!
# The function of Lemma 45.3 with its bound

For a list `c` of rational numbers in the format of a code, of degree `n` with the multiplication
table `c_{ij}^l`: `codeR c` is the least positive integer `r` for which every `r c_{ij}^l` is an
integer (the least common multiple of the denominators), `codeV c` the largest of `1` and the
`|r c_{ij}^l|`, and `codeNemb c = (2n²)^(2n²) (2r + 4n²v)^(4n⁴)` (equation (45.nemb)).

The function `boundedEmbedding`:
1. returns `none` unless the list has the format of a code and its system has a real solution;
2. forms `2n` polynomials: for the coordinate `m` (the real part of `ε_{m/2}` for even `m`, the
   imaginary part for odd `m`), the first monic integer polynomial `Q` of degree at most `2n²`
   with `|q_i| ≤ C(N, i) (2nv)^(N-i)` such that the sentence "every solution `y` of the system has
   `Q(2r y_m) = 0`" is true (`selQ`); the polynomial of the description is `P(x) = Q(2rx)`
   (`scaleP`);
3. computes beforehand the lists of descriptions (`candidates`): for every list of `2n` integers
   `k_m` with `|k_m| ≤ nv n_emb`, the polynomials `P_m` with the intervals from `(k_m - 1)/n_emb`
   to `(k_m + 1)/n_emb`;
4. returns the first of these lists for which the sentence "the numbers so described solve the
   system" is true.

Every piece is computable (`boundedEmbedding_computable`, `candidates_computable`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.EmbeddingBound

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open SymPlGH.Decision.MatrixCode (toRat toRat_primrec)
open SymPlGH.Decision (intAdd_primrec intMul_primrec intNatCast_primrec intNatAbs_primrec
  natGcd_primrec ratNum_primrec ratDen_primrec)
open SymPlGH.Algorithm.Language (intSub_primrec intLe_primrec)

/-! ### The numbers of the code -/

/-- The degree `n`. -/
def codeDeg (c : Code) : ℕ := c.1.length

/-- The entry `c_{ij}^l` of the multiplication table, as a code of a rational number. -/
def tabEntry (c : Code) (i j l : ℕ) : ℤ × ℕ := ((c.2.1.getD i []).getD j []).getD l (0, 1)

/-- The entry `c_{ij}^l` of the multiplication table. -/
def codeTab (c : Code) (i j l : ℕ) : ℚ := toRat (tabEntry c i j l)

/-- The triples `(i, j, l)` with `i, j, l < n`. -/
def triples (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun i => (List.range n).flatMap fun j => (List.range n).map fun l => (i, j, l)

theorem mem_triples {n : ℕ} {t : ℕ × ℕ × ℕ} : t ∈ triples n ↔ t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n := by
  obtain ⟨i, j, l⟩ := t
  simp [triples]

/-- One step of the least common multiple of the denominators. -/
def lcmStep (c : Code) (p : ℕ × (ℕ × ℕ × ℕ)) : ℕ := Nat.lcm p.1 (codeTab c p.2.1 p.2.2.1 p.2.2.2).den

/-- **The least positive integer `r` for which every `r c_{ij}^l` is an integer.** -/
def codeR (c : Code) : ℕ := (triples (codeDeg c)).foldl (fun a t => lcmStep c (a, t)) 1

/-- The integers `r c_{ij}^l`. -/
def codeW (c : Code) (i j l : ℕ) : ℤ :=
  (codeTab c i j l).num * ((codeR c / (codeTab c i j l).den : ℕ) : ℤ)

/-- One step of the largest of the `|r c_{ij}^l|`. -/
def maxStep (c : Code) (p : ℕ × (ℕ × ℕ × ℕ)) : ℕ := max p.1 (codeW c p.2.1 p.2.2.1 p.2.2.2).natAbs

/-- **The largest of `1` and the `|r c_{ij}^l|`.** -/
def codeV (c : Code) : ℕ := (triples (codeDeg c)).foldl (fun a t => maxStep c (a, t)) 1

/-- `ϱ = 2r + 4n²v`. -/
def codeRho (c : Code) : ℕ := 2 * codeR c + 4 * codeDeg c ^ 2 * codeV c

/-- **`n_emb = (2n²)^(2n²) (2r + 4n²v)^(4n⁴)`**, equation (45.nemb). -/
def codeNemb (c : Code) : ℕ :=
  (2 * codeDeg c ^ 2) ^ (2 * codeDeg c ^ 2) * codeRho c ^ (4 * codeDeg c ^ 4)

/-- `Λ = 2nv`, the bound of the eigenvalues. -/
def codeLam (c : Code) : ℕ := 2 * codeDeg c * codeV c

/-- A bound of the coefficients of the candidate polynomials. -/
def codeBox (c : Code) : ℕ := (1 + codeLam c) ^ (2 * codeDeg c ^ 2)

/-! ### The polynomials -/

/-- The candidates for `Q`: monic integer polynomials of degree at most `2n²` with bounded
coefficients, as lists of coefficients from the constant term. -/
def polyCands (c : Code) : List (List ℤ) :=
  (List.range (2 * codeDeg c ^ 2 + 1)).flatMap fun N => (boxLists (codeBox c) N).map fun l => l ++ [1]

/-- The binomial coefficient by factorials. -/
def chooseF (N i : ℕ) : ℕ := N.factorial / (i.factorial * (N - i).factorial)

theorem chooseF_eq {N i : ℕ} (h : i ≤ N) : chooseF N i = N.choose i := by
  rw [chooseF, Nat.choose_eq_factorial_div_factorial h]

/-- The coefficient test `|q_i| ≤ C(N, i) Λ^(N-i)`. -/
def synOK (c : Code) (Q : List ℤ) : Bool :=
  (List.range Q.length).all fun i =>
    decide ((Q.getD i 0).natAbs ≤ chooseF (Q.length - 1) i * codeLam c ^ (Q.length - 1 - i))

/-- **The polynomial of the description**, `P(x) = Q(2rx)`. -/
def scaleP (r : ℕ) (Q : List ℤ) : List ℤ :=
  (List.range Q.length).map fun i => Q.getD i 0 * (2 * (r : ℤ)) ^ i

/-- The code of "some solution `y` of the system has `P(y_m) ≠ 0`". -/
def testTokens (c : Code) (m : ℕ) (Q : List ℤ) : List Token :=
  exTokens (2 * codeDeg c)
    (embedTokens c ++ [(0, (polyAt (scaleP (codeR c) Q) m, neC)), (3, noAtom)])

/-- `Q` passes the coefficient test and every solution has `Q(2r y_m) = 0`. -/
def goodQ (c : Code) (m : ℕ) (Q : List ℤ) : Bool :=
  synOK c Q && !decideTokens (testTokens c m Q)

/-- **The selected polynomial for the coordinate `m`.** -/
def selQ (c : Code) (m : ℕ) : List ℤ := (searchList (polyCands c) (goodQ c m)).getD [1]

/-- The `2n` polynomials of the descriptions. -/
def selPs (c : Code) : List (List ℤ) :=
  Nat.rec (motive := fun _ => List (List ℤ)) []
    (fun m acc => acc ++ [scaleP (codeR c) (selQ c m)]) (2 * codeDeg c)

theorem selPs_eq (c : Code) :
    selPs c = (List.range (2 * codeDeg c)).map fun m => scaleP (codeR c) (selQ c m) := by
  unfold selPs
  generalize 2 * codeDeg c = k
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.map_append, ← ih]; rfl

/-- The descriptions with the polynomials `ps` and the integers `kl`. -/
def descsOf (ps : List (List ℤ)) (kl : List ℤ) (ne : ℕ) : List Iso :=
  (List.range ps.length).map fun m => (ps.getD m [], ((kl.getD m 0) - 1, ne), ((kl.getD m 0) + 1, ne))

/-- **The lists of descriptions computed beforehand**, one for every list of `2n` integers of
absolute value at most `nv n_emb`. -/
def candidates (c : Code) : List (List Iso) :=
  (boxLists (codeDeg c * codeV c * codeNemb c) (2 * codeDeg c)).map fun kl =>
    descsOf (selPs c) kl (codeNemb c)

/-- **The function of Lemma 45.3, with its bound.** -/
def boundedEmbedding (c : Code) : Option (List Iso) :=
  if decide (IsCodeFormat c) && decideTokens (exTokens (2 * codeDeg c) (embedTokens c)) then
    searchList (candidates c) fun ds => decideTokens (describeTokens ds (embedTokens c))
  else none

/-! ### Computability -/

section Primrec

attribute [local instance] SymPlGH.Decision.ratPrimcodable

variable {α : Type} [Primcodable α]

theorem codeDeg_primrec : Primrec codeDeg := Primrec.list_length.comp Primrec.fst

theorem tabEntry_comp {f : α → Code} {g h k : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) (hh : Primrec h) (hk : Primrec k) :
    Primrec fun a => tabEntry (f a) (g a) (h a) (k a) := by
  unfold tabEntry
  exact (Primrec.list_getD (0, 1)).comp ((Primrec.list_getD []).comp ((Primrec.list_getD []).comp
    (Primrec.fst.comp (Primrec.snd.comp hf)) hg) hh) hk

theorem den_comp {f : α → Code} {g h k : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) (hh : Primrec h) (hk : Primrec k) :
    Primrec fun a => (codeTab (f a) (g a) (h a) (k a)).den := by
  unfold codeTab
  exact ratDen_primrec.comp (toRat_primrec.comp (tabEntry_comp hf hg hh hk))

theorem num_comp {f : α → Code} {g h k : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) (hh : Primrec h) (hk : Primrec k) :
    Primrec fun a => (codeTab (f a) (g a) (h a) (k a)).num := by
  unfold codeTab
  exact ratNum_primrec.comp (toRat_primrec.comp (tabEntry_comp hf hg hh hk))

theorem triples_primrec : Primrec triples := by
  have hi : Primrec₂ fun (n : ℕ) (i : ℕ) =>
      (List.range n).flatMap fun j => (List.range n).map fun l => (i, j, l) := by
    refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) ?_
    refine (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) ?_)
    exact (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
  unfold triples
  exact Primrec.list_flatMap Primrec.list_range hi

theorem natLcm_primrec : Primrec₂ Nat.lcm :=
  (Primrec.nat_div.comp (Primrec.nat_mul.comp Primrec.fst Primrec.snd)
    (natGcd_primrec.comp Primrec.fst Primrec.snd)).to₂.of_eq fun a b => rfl

theorem p1 : Primrec fun p : Code × (ℕ × (ℕ × ℕ × ℕ)) => p.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
theorem p2 : Primrec fun p : Code × (ℕ × (ℕ × ℕ × ℕ)) => p.2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
theorem p3 : Primrec fun p : Code × (ℕ × (ℕ × ℕ × ℕ)) => p.2.2.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

theorem lcmStep_primrec : Primrec₂ lcmStep := by
  show Primrec fun p : Code × (ℕ × (ℕ × ℕ × ℕ)) =>
    Nat.lcm p.2.1 (codeTab p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).den
  exact natLcm_primrec.comp (Primrec.fst.comp Primrec.snd) (den_comp Primrec.fst p1 p2 p3)

theorem codeR_primrec : Primrec codeR := by
  unfold codeR
  exact Primrec.list_foldl (triples_primrec.comp codeDeg_primrec) (Primrec.const 1)
    lcmStep_primrec

theorem codeW_comp {f : α → Code} {g h k : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) (hh : Primrec h) (hk : Primrec k) :
    Primrec fun a => codeW (f a) (g a) (h a) (k a) := by
  unfold codeW
  exact intMul_primrec.comp (num_comp hf hg hh hk)
    (intNatCast_primrec.comp (Primrec.nat_div.comp (codeR_primrec.comp hf) (den_comp hf hg hh hk)))

theorem maxStep_primrec : Primrec₂ maxStep := by
  show Primrec fun p : Code × (ℕ × (ℕ × ℕ × ℕ)) =>
    max p.2.1 (codeW p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).natAbs
  exact Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
    (intNatAbs_primrec.comp (codeW_comp Primrec.fst p1 p2 p3))

theorem codeV_primrec : Primrec codeV := by
  unfold codeV
  exact Primrec.list_foldl (triples_primrec.comp codeDeg_primrec) (Primrec.const 1)
    maxStep_primrec

theorem natPow_primrec : Primrec₂ fun a b : ℕ => a ^ b := by
  have h := Primrec.nat_rec' (f := fun p : ℕ × ℕ => p.2) (g := fun _ => (1 : ℕ))
    (h := fun p q => q.2 * p.1) Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).to₂
  refine h.to₂.of_eq fun a b => ?_
  simp only
  induction b with
  | zero => simp
  | succ b ih => rw [pow_succ, ← ih]

theorem intPow_primrec : Primrec₂ fun (z : ℤ) (k : ℕ) => z ^ k := by
  have h' := Primrec.nat_rec' (f := fun p : ℤ × ℕ => p.2) (g := fun _ => (1 : ℤ))
    (h := fun p q => q.2 * p.1) Primrec.snd (Primrec.const 1)
    (intMul_primrec.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).to₂
  refine h'.to₂.of_eq fun z k => ?_
  simp only
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← ih]

theorem codeRho_primrec : Primrec codeRho := by
  unfold codeRho
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) codeR_primrec)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4)
      (natPow_primrec.comp codeDeg_primrec (Primrec.const 2))) codeV_primrec)

theorem codeNemb_primrec : Primrec codeNemb := by
  have hn2 : Primrec fun c : Code => 2 * codeDeg c ^ 2 :=
    Primrec.nat_mul.comp (Primrec.const 2) (natPow_primrec.comp codeDeg_primrec (Primrec.const 2))
  unfold codeNemb
  exact Primrec.nat_mul.comp (natPow_primrec.comp hn2 hn2)
    (natPow_primrec.comp codeRho_primrec (Primrec.nat_mul.comp (Primrec.const 4)
      (natPow_primrec.comp codeDeg_primrec (Primrec.const 4))))

theorem codeLam_primrec : Primrec codeLam := by
  unfold codeLam
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) codeDeg_primrec) codeV_primrec

theorem codeBox_primrec : Primrec codeBox := by
  unfold codeBox
  exact natPow_primrec.comp (Primrec.nat_add.comp (Primrec.const 1) codeLam_primrec)
    (Primrec.nat_mul.comp (Primrec.const 2) (natPow_primrec.comp codeDeg_primrec (Primrec.const 2)))

theorem polyCands_primrec : Primrec polyCands := by
  have hinner : Primrec₂ fun (c : Code) (N : ℕ) => (boxLists (codeBox c) N).map fun l => l ++ [1] :=
    Primrec.list_map (boxLists_primrec.comp (codeBox_primrec.comp Primrec.fst) Primrec.snd)
      (Primrec.list_append.comp Primrec.snd (Primrec.const [1])).to₂
  unfold polyCands
  exact Primrec.list_flatMap (Primrec.list_range.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (natPow_primrec.comp codeDeg_primrec (Primrec.const 2)))
    (Primrec.const 1))) hinner

theorem chooseF_primrec : Primrec₂ chooseF := by
  show Primrec fun p : ℕ × ℕ => p.1.factorial / (p.2.factorial * (p.1 - p.2).factorial)
  exact Primrec.nat_div.comp (SymPlGH.Algorithm.primrec_factorial.comp Primrec.fst)
    (Primrec.nat_mul.comp (SymPlGH.Algorithm.primrec_factorial.comp Primrec.snd)
      (SymPlGH.Algorithm.primrec_factorial.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd)))

theorem list_all_primrec {β : Type} [Primcodable β] {f : α → List β}
    {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).all (p a) := by
  have h := Primrec.list_foldl (σ := Bool) (f := f) (g := fun _ => true)
    (h := fun a (q : Bool × β) => q.1 && p a q.2) hf (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂
  refine h.of_eq fun a => ?_
  generalize f a = l
  have : ∀ b : Bool, l.foldl (fun acc x => acc && p a x) b = (b && l.all (p a)) := by
    induction l with
    | nil => simp
    | cons x xs ih => intro b; simp [ih, Bool.and_assoc]
  simpa using this true

theorem synOK_primrec : Primrec₂ synOK := by
  have hp : Primrec₂ fun (q : Code × List ℤ) (i : ℕ) =>
      decide ((q.2.getD i 0).natAbs ≤ chooseF (q.2.length - 1) i * codeLam q.1 ^ (q.2.length - 1 - i)) := by
    have ha : Primrec fun p : (Code × List ℤ) × ℕ => (p.1.2.getD p.2 0).natAbs :=
      intNatAbs_primrec.comp ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
        Primrec.snd)
    have hb : Primrec fun p : (Code × List ℤ) × ℕ =>
        chooseF (p.1.2.length - 1) p.2 * codeLam p.1.1 ^ (p.1.2.length - 1 - p.2) :=
      Primrec.nat_mul.comp (chooseF_primrec.comp (Primrec.nat_sub.comp
          (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)) Primrec.snd)
        (natPow_primrec.comp (codeLam_primrec.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.nat_sub.comp (Primrec.nat_sub.comp
            (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)) Primrec.snd))
    exact (PrimrecRel.comp Primrec.nat_le ha hb).decide.to₂
  show Primrec fun q : Code × List ℤ => (List.range q.2.length).all fun i =>
    decide ((q.2.getD i 0).natAbs ≤ chooseF (q.2.length - 1) i * codeLam q.1 ^ (q.2.length - 1 - i))
  exact list_all_primrec (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) hp

theorem scaleP_primrec : Primrec₂ scaleP := by
  have h : Primrec₂ fun (q : ℕ × List ℤ) (i : ℕ) => q.2.getD i 0 * (2 * (q.1 : ℤ)) ^ i :=
    intMul_primrec.comp ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (intPow_primrec.comp (intMul_primrec.comp (Primrec.const 2)
        (intNatCast_primrec.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)
  show Primrec fun q : ℕ × List ℤ => (List.range q.2.length).map fun i =>
    q.2.getD i 0 * (2 * (q.1 : ℤ)) ^ i
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) h

theorem polyAt_primrec : Primrec₂ polyAt := by
  have hrep : Primrec fun j : ℕ => List.replicate j (0 : ℕ) :=
    (Primrec.list_map Primrec.list_range (Primrec.const 0).to₂).of_eq fun j => by simp
  have h : Primrec₂ fun (q : List ℤ × ℕ) (k : ℕ) =>
      ((q.1.getD k 0, List.replicate q.2 0 ++ [k]) : ℤ × List ℕ) :=
    Primrec.pair ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.list_append.comp (hrep.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
  show Primrec fun q : List ℤ × ℕ => (List.range q.1.length).map fun k =>
    ((q.1.getD k 0, List.replicate q.2 0 ++ [k]) : ℤ × List ℕ)
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) h

theorem descsOf_primrec : Primrec fun p : List (List ℤ) × List ℤ × ℕ => descsOf p.1 p.2.1 p.2.2 := by
  have hk : Primrec₂ fun (p : List (List ℤ) × List ℤ × ℕ) (m : ℕ) => p.2.1.getD m 0 :=
    (Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have h : Primrec₂ fun (p : List (List ℤ) × List ℤ × ℕ) (m : ℕ) =>
      ((p.1.getD m [], ((p.2.1.getD m 0) - 1, p.2.2), ((p.2.1.getD m 0) + 1, p.2.2)) : Iso) :=
    Primrec.pair ((Primrec.list_getD []).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.pair (Primrec.pair (intSub_primrec.comp hk (Primrec.const 1))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.pair (intAdd_primrec.comp hk (Primrec.const 1))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  unfold descsOf
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) h

theorem testTokens_computable :
    Computable fun p : Code × ℕ × List ℤ => testTokens p.1 p.2.1 p.2.2 := by
  have htail : Computable fun p : Code × ℕ × List ℤ =>
      ([(0, (polyAt (scaleP (codeR p.1) p.2.2) p.2.1, neC)), (3, noAtom)] : List Token) := by
    refine (Primrec.list_cons.comp ?_ (Primrec.const [((3 : ℕ), noAtom)])).to_comp
    refine Primrec.pair (Primrec.const 0) (Primrec.pair ?_ (Primrec.const neC))
    exact polyAt_primrec.comp (scaleP_primrec.comp (codeR_primrec.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp Primrec.snd)
  have hcode : Computable fun p : Code × ℕ × List ℤ =>
      embedTokens p.1 ++ [(0, (polyAt (scaleP (codeR p.1) p.2.2) p.2.1, neC)), (3, noAtom)] :=
    Computable.list_append.comp (embedTokens_computable.comp Computable.fst) htail
  have h := exTokens_computable.comp (Computable.pair
    ((Primrec.nat_mul.comp (Primrec.const 2) (codeDeg_primrec.comp Primrec.fst)).to_comp) hcode)
  unfold testTokens
  exact h

theorem goodQ_computable : Computable fun p : (Code × ℕ) × List ℤ => goodQ p.1.1 p.1.2 p.2 := by
  have h1 : Computable fun p : (Code × ℕ) × List ℤ => synOK p.1.1 p.2 :=
    (synOK_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to_comp
  have h0 : Computable fun p : (Code × ℕ) × List ℤ => ((p.1.1, p.1.2, p.2) : Code × ℕ × List ℤ) :=
    Computable.pair (Computable.fst.comp Computable.fst) (Computable.pair
      (Computable.snd.comp Computable.fst) Computable.snd)
  have h2 : Computable fun p : (Code × ℕ) × List ℤ => testTokens p.1.1 p.1.2 p.2 := by
    have h := testTokens_computable.comp h0
    simpa only using h
  have h3 : Computable fun p : (Code × ℕ) × List ℤ => decideTokens (testTokens p.1.1 p.1.2 p.2) :=
    decideTokens_computable.comp h2
  have h4 := Primrec.and.to_comp.comp h1 (Primrec.not.to_comp.comp h3)
  unfold goodQ
  simpa only using h4

theorem selQ_computable : Computable fun p : Code × ℕ => selQ p.1 p.2 := by
  have hs := searchList_computable (g := fun p : Code × ℕ => polyCands p.1)
    (p := fun p Q => goodQ p.1 p.2 Q) (polyCands_primrec.comp Primrec.fst).to_comp
    goodQ_computable.to₂
  have h := Computable.option_getD hs (Computable.const [1])
  unfold selQ
  simpa only using h

theorem selPs_computable : Computable selPs := by
  have hq : Computable fun p : Code × (ℕ × List (List ℤ)) => selQ p.1 p.2.1 := by
    have h0 : Computable fun p : Code × (ℕ × List (List ℤ)) => ((p.1, p.2.1) : Code × ℕ) :=
      Computable.pair Computable.fst (Computable.fst.comp Computable.snd)
    have h := selQ_computable.comp h0
    simpa only using h
  have hsc : Computable fun p : Code × (ℕ × List (List ℤ)) => scaleP (codeR p.1) (selQ p.1 p.2.1) := by
    have h := (scaleP_primrec.to_comp).comp (codeR_primrec.to_comp.comp Computable.fst) hq
    simpa only using h
  have hstep : Computable₂ fun (c : Code) (p : ℕ × List (List ℤ)) =>
      p.2 ++ [scaleP (codeR c) (selQ c p.1)] := by
    have h := Computable.list_append.comp (Computable.snd.comp Computable.snd)
      (Computable.list_cons.comp hsc (Computable.const []))
    exact h.to₂
  have h := Computable.nat_rec (f := fun c => 2 * codeDeg c) (g := fun _ => ([] : List (List ℤ)))
    ((Primrec.nat_mul.comp (Primrec.const 2) codeDeg_primrec).to_comp) (Computable.const []) hstep
  unfold selPs
  simpa only using h

/-- **The lists of descriptions are computed from the input.** -/
theorem candidates_computable : Computable candidates := by
  have hG : Primrec fun p : Code × List (List ℤ) =>
      (boxLists (codeDeg p.1 * codeV p.1 * codeNemb p.1) (2 * codeDeg p.1)).map fun kl =>
        descsOf p.2 kl (codeNemb p.1) := by
    refine Primrec.list_map (boxLists_primrec.comp ?_ ?_) ?_
    · exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (codeDeg_primrec.comp Primrec.fst)
        (codeV_primrec.comp Primrec.fst)) (codeNemb_primrec.comp Primrec.fst)
    · exact Primrec.nat_mul.comp (Primrec.const 2) (codeDeg_primrec.comp Primrec.fst)
    · exact (descsOf_primrec.comp (Primrec.pair (Primrec.snd.comp Primrec.fst)
        (Primrec.pair Primrec.snd (codeNemb_primrec.comp (Primrec.fst.comp Primrec.fst))))).to₂
  have h := hG.to_comp.comp (Computable.pair Computable.id selPs_computable)
  unfold candidates
  simpa only [id] using h

/-- **The function is computable.** -/
theorem boundedEmbedding_computable : Computable boundedEmbedding := by
  have hf : Computable fun c : Code => decide (IsCodeFormat c) :=
    isCodeFormat_primrec.decide.to_comp
  have he : Computable fun c : Code => exTokens (2 * codeDeg c) (embedTokens c) := by
    have h := exTokens_computable.comp
      (((Primrec.nat_mul.comp (Primrec.const 2) codeDeg_primrec).to_comp).pair embedTokens_computable)
    simpa only using h
  have hs : Computable fun c : Code => decideTokens (exTokens (2 * codeDeg c) (embedTokens c)) :=
    decideTokens_computable.comp he
  have hd : Computable fun p : Code × List Iso => describeTokens p.2 (embedTokens p.1) := by
    have h := describeTokens_computable.comp
      (Computable.pair Computable.snd (embedTokens_computable.comp Computable.fst))
    simpa only using h
  have hsearch : Computable fun c : Code =>
      searchList (candidates c) fun ds => decideTokens (describeTokens ds (embedTokens c)) :=
    searchList_computable candidates_computable (decideTokens_computable.comp hd).to₂
  have hc : Computable fun c : Code =>
      (decide (IsCodeFormat c) && decideTokens (exTokens (2 * codeDeg c) (embedTokens c))) := by
    have h := Primrec.and.to_comp.comp hf hs
    simpa only using h
  have h := Computable.cond hc hsearch (Computable.const none)
  refine h.of_eq fun c => ?_
  unfold boundedEmbedding
  cases (decide (IsCodeFormat c) && decideTokens (exTokens (2 * codeDeg c) (embedTokens c))) <;> rfl

end Primrec

end SymPlGH.Paper.EmbeddingBound
