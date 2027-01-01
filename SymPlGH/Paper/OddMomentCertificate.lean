module

public import SymPlGH.Decision.Compile.Bal.Univ.UnivQ
public import SymPlGH.Decision.Mixed.Pairs
public import SymPlGH.Decision.Arithmetic.MixedUnit

@[expose] public section

attribute [local simp] Function.swap

/-!
# The certificate of Section 43

The certificate of the case of a nonzero moment at an odd degree (Section 43.3), with the data
(M1) to (M4), its identities and its certified space `V` (43.certified). Section 43 has no numbering,
`𝒩 = ℂ` (Section 43.2, "the case `𝒩 = ℂ` is that of no numbering, and it is the case of the present
section"): wires are spaces `ℂ^d`, strings are tensor products and maps are matrices. A map from a
string of total dimension `n` to one of total dimension `m` is a flat matrix (`FM`) read in its box of
`m` rows and `n` columns; a vector on a string is a matrix with one column. Tensor products of strings
are Kronecker products (`fkron`), composition is `fmul`, the adjoint is `fadj`.

* The colour wire `C = ℂ^q` and the given tensors are parameters: `q` and a list `giv` of pairs
  `(n, σ)`, a vector `σ` on the string `C^n`. The cup of `C` is `cupC q`.
* (M1) `Reps`: representatives `r_a` on strings `T_a = C^{len a}` and the coefficients of the vectors
  (R1) (each given tensor and the number `1` on the empty string), (R2) (`r_a ⊗ r_{a'}`) and (R3)
  (`Σ_x e_x ⊗ r_a ⊗ e_x`), each a sum `Σ_a A_{v,a} r_a`.
* (M2) `Calc`: the exchangeable wires `𝒳 = X false` and `𝒳^∨ = X true` with their cups, exchanges and
  further tensors; the remainders `R_1, …, R_n` (`Lt.rem i` is `R_{i+1}`; the remainder `R_0` is the
  empty string), the listed maps `b : R_i B_b → R_{i'}`, the passages `c_{X,i} : X R_i → R_i X` and the
  comparisons `R_i R_{i'} → ⊕ R_j B`, given by their parts.
* (M3) `Enc`: the string `X_C` of the colour wire, `J_C : C → X_C`, the left inverses `M_T` for the
  strings `T_a` and `C C`, and a map for each coefficient and for the cup.
* (M4) The lists of Lemma 43.1 (spanning diagrams) are computed from the integers of (M2): the list
  for a pair of strings `U, U'` of exchangeable wires is the universal list of the integer shape
  (`m4List`), a list of diagram expressions in the cups, the exchanges and the further tensors. The
  certificate carries the computed lists, which is its completion; `Ex U U'` is the span of their
  values.

The calculus of Section 43.2: a standard string is a remainder followed by exchangeable wires
(`Std`); appending a wire (`app`) carries it to the front of the exchangeable wires and absorbs it by
the comparison; the encoding `enc` of a string appends its wires one at a time, from `R_0`; the spaces
`ctx` are those of (43.ctx). The identities of the certificate (`Cert.Holds`) are (R1) to (R3); the
relations of exchangeable wires, the unitarity of the passages and the isometry of the comparisons;
the two equations of Lemma 43.3 (given tensors) for each pair of (M3) and `M_T J_T = 1`; the
memberships (H1) to (H3) of Lemma 43.2 (the context lemma); and the membership in `ctx` of the
encoding of each map of (M3). The certified space is `Cert.V`, a space of vectors on `C C`. The
sentence of the certificate (`Cert.Sentence`) adds that the head–tail differences at a list of pairs
of entries vanish on `V`.
-/

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Spaces
open scoped BigOperators

/-! ### Strings of the colour wire -/

/-- **The cup of the colour wire** `Σ_x e_x ⊗ e_x`, a vector on `C C`. -/
def cupC (q : ℕ) : FM := fun i j => if j = 0 ∧ i < q * q ∧ i / q = i % q then 1 else 0

/-- **A vector with a wire bent round it**: `Σ_x e_x ⊗ v ⊗ e_x` for a vector `v` on `C^n`. -/
def bendC (q n : ℕ) (v : FM) : FM := fun i j =>
  if j = 0 ∧ i < q * q ^ n * q ∧ i / (q ^ n * q) = i % q then v (i / q % q ^ n) 0 else 0

/-- The Kronecker power `J^{⊗ n}` of an `r × c` matrix. -/
def kpow (r c : ℕ) (J : FM) : ℕ → FM
  | 0 => fid 1
  | n + 1 => fkron r c (r ^ n) (c ^ n) J (kpow r c J n)

/-! ### (M1) Representatives -/

/-- **A list of representatives with its coefficients** (M1), for the colour wire `ℂ^q` and the given
tensors `giv`. -/
structure Reps (q : ℕ) (giv : List (ℕ × FM)) where
  /-- The number of representatives. -/
  N : ℕ
  /-- The length of the string `T_a = C^{len a}`. -/
  len : ℕ → ℕ
  /-- The representative `r_a`, a vector on `T_a`. -/
  r : ℕ → FM
  /-- The coefficients `A_{σ,a} : T_a → C^n` of the given tensor `σ` numbered `k` (R1). -/
  c1 : ℕ → ℕ → FM
  /-- The coefficients `A_{1,a} : T_a → ℂ` of the number `1` on the empty string (R1). -/
  c1one : ℕ → FM
  /-- The coefficients `A_{cup,a} : T_a → C C` of the cup of the colour wire (R1). -/
  c1cup : ℕ → FM
  /-- The coefficients of `r_a ⊗ r_{a'}`: `c2 a a' b : T_b → T_a T_{a'}` (R2). -/
  c2 : ℕ → ℕ → ℕ → FM
  /-- The coefficients of `Σ_x e_x ⊗ r_a ⊗ e_x`: `c3 a b : T_b → C T_a C` (R3). -/
  c3 : ℕ → ℕ → FM

namespace Reps

variable {q : ℕ} {giv : List (ℕ × FM)} (P : Reps q giv)

/-- The dimension of the string `T_a`. -/
def dimT (a : ℕ) : ℕ := q ^ P.len a

/-- The combination `Σ_a A_a r_a` of a vector on a string of dimension `m`. -/
def comb (m : ℕ) (A : ℕ → FM) : FM := ∑ a ∈ Finset.range P.N, fmul m (P.dimT a) 1 (A a) (P.r a)

/-- **The identities (R1) to (R3).** -/
structure Holds : Prop where
  /-- (R1): each given tensor is a combination of the representatives. -/
  r1 : ∀ k < giv.length, (giv.getD k (0, 0)).2 = P.comb (q ^ (giv.getD k (0, 0)).1) (P.c1 k)
  /-- (R1): the number `1` on the empty string. -/
  r1one : fid 1 = P.comb 1 P.c1one
  /-- (R1): the cup of the colour wire, a given tensor (Section 43.1). -/
  r1cup : cupC q = P.comb (q ^ 2) P.c1cup
  /-- (R2): each juxtaposition `r_a ⊗ r_{a'}`. -/
  r2 : ∀ a < P.N, ∀ a' < P.N,
    fkron (P.dimT a) 1 (P.dimT a') 1 (P.r a) (P.r a') = P.comb (q ^ (P.len a + P.len a')) (P.c2 a a')
  /-- (R3): each `r_a` with a wire bent round it. -/
  r3 : ∀ a < P.N, bendC q (P.len a) (P.r a) = P.comb (q ^ (P.len a + 2)) (P.c3 a)

end Reps

/-! ### (M2) Exchangeable wires and remainders -/

/-- **The wires of the calculus**: the exchangeable wire `𝒳` (`ex false`), its dual `𝒳^∨`
(`ex true`), and the remainder `R_{i+1}` (`rem i`). -/
inductive Lt
  | ex (b : Bool)
  | rem (i : ℕ)
  deriving DecidableEq

/-- **A standard string** `R_i U`: a remainder (`none` for the empty remainder `R_0`, `some l` for
`R_{l+1}`) followed by a string of exchangeable wires. -/
abbrev Std := Option ℕ × List Bool

/-- **The data (M2)**: exchangeable wires with their further tensors; remainders with listed maps,
passages and comparisons. -/
structure Calc where
  /-- The dimensions of `𝒳` (`false`) and `𝒳^∨` (`true`). -/
  dX : Bool → ℕ
  /-- The cups `1 → 𝒳 𝒳^∨` (`false`) and `1 → 𝒳^∨ 𝒳` (`true`). -/
  cup : Bool → FM
  /-- The exchange `X_b X_{b'} → X_{b'} X_b` on each ordered pair. -/
  exch : Bool → Bool → FM
  /-- The further tensors: maps between strings of exchangeable wires. -/
  ftens : List (List Bool × List Bool × FM)
  /-- The number of remainders `R_1, …, R_n` besides the empty remainder `R_0`. -/
  nRem : ℕ
  /-- The dimension of `R_{l+1}`. -/
  remDim : ℕ → ℕ
  /-- The listed maps `b : R_i B_b → R_{i'}`: `(i, B_b, i', b)`. -/
  lmaps : List (Option ℕ × List Bool × Option ℕ × FM)
  /-- The passages `c_{X_b, l} : X_b R_{l+1} → R_{l+1} X_b`. -/
  pass : Bool → ℕ → FM
  /-- The comparison `R_{l+1} R_{l'+1} → ⊕ R_j B`, by its parts. -/
  cmp : ℕ → ℕ → List (Std × FM)

namespace Calc

variable (K : Calc)

/-- The dimension of a wire. -/
def ldim : Lt → ℕ
  | .ex b => K.dX b
  | .rem l => K.remDim l

/-- The dimension of a string of wires. -/
def sz (w : List Lt) : ℕ := (w.map K.ldim).prod

/-- The wires of a standard string. -/
def stdL (p : Std) : List Lt := (p.1.elim [] fun l => [Lt.rem l]) ++ p.2.map Lt.ex

/-- The dimension of a standard string. -/
def ssz (p : Std) : ℕ := K.sz (stdL p)

/-- The dimension of a string of exchangeable wires. -/
def xsz (U : List Bool) : ℕ := K.sz (U.map Lt.ex)

/-- The identity of a string. -/
def one (w : List Lt) : FM := fid (K.sz w)

/-- The juxtaposition `f ⊗ g` of a map `f : w₁ → w₁'` and a map `g : w₂ → w₂'`. -/
def jx (w₁' w₁ w₂' w₂ : List Lt) (f g : FM) : FM := fkron (K.sz w₁') (K.sz w₁) (K.sz w₂') (K.sz w₂) f g

/-- The composite `g f` of `f : w → w'` and `g : w' → w''`. -/
def cp (w'' w' w : List Lt) (g f : FM) : FM := fmul (K.sz w'') (K.sz w') (K.sz w) g f

/-- The adjoint of a map `f : w → w'`. -/
def ad (w' w : List Lt) (f : FM) : FM := fadj (K.sz w') (K.sz w) f

/-- **The passage of one wire past another**: `u L → L u` for an exchangeable `u`, by the exchange if
`L` is exchangeable and by the passage if `L` is a remainder. -/
def pas (u : Bool) : Lt → FM
  | .ex b => K.exch u b
  | .rem l => K.pass u l

/-- **The passage of a wire `L` to the front of a string `U` of exchangeable wires**
`c_{U,L} : U L → L U`, one wire at a time. -/
def cfront (L : Lt) : List Bool → FM
  | [] => K.one [L]
  | u :: U =>
    K.cp (L :: Lt.ex u :: U.map Lt.ex) (Lt.ex u :: L :: U.map Lt.ex) (Lt.ex u :: U.map Lt.ex ++ [L])
      (K.jx [L, Lt.ex u] [Lt.ex u, L] (U.map Lt.ex) (U.map Lt.ex) (K.pas u L) (K.one (U.map Lt.ex)))
      (K.jx [Lt.ex u] [Lt.ex u] (L :: U.map Lt.ex) (U.map Lt.ex ++ [L]) (K.one [Lt.ex u]) (cfront L U))

/-- **The passage of an exchangeable wire through a string** `c_{X_b, X} : X_b X → X X_b`, one wire at
a time. -/
def cthrough (b : Bool) : List Lt → FM
  | [] => K.one [Lt.ex b]
  | L :: X =>
    K.cp (L :: X ++ [Lt.ex b]) (L :: Lt.ex b :: X) (Lt.ex b :: L :: X)
      (K.jx [L] [L] (X ++ [Lt.ex b]) (Lt.ex b :: X) (K.one [L]) (cthrough b X))
      (K.jx [L, Lt.ex b] [Lt.ex b, L] X X (K.pas b L) (K.one X))

/-- **The comparison with a wire** `R_i L → ⊕ R_j B`: the identity for an exchangeable `L`, which becomes
the first exchangeable wire, and for `R_0`; the comparison for two remainders. -/
def cmpW : Option ℕ → Lt → List (Std × FM)
  | i, .ex b => [((i, [b]), K.one ((i.elim [] fun l => [Lt.rem l]) ++ [Lt.ex b]))]
  | none, .rem l => [((some l, []), K.one [Lt.rem l])]
  | some i, .rem l => K.cmp i l

/-- **Appending a wire** to a standard string, `app_{iU}(L) = (cmp_{i,L} ⊗ 1_U)(1_{R_i} ⊗ c_{U,L})`, by
its parts `R_i U L → R_j B U`. -/
def app (p : Std) (L : Lt) : List (Std × FM) :=
  (K.cmpW p.1 L).map fun e =>
    ((e.1.1, e.1.2 ++ p.2),
      fmul (K.ssz (e.1.1, e.1.2 ++ p.2)) (K.ssz (p.1, []) * K.ldim L * K.xsz p.2) (K.ssz p * K.ldim L)
        (fkron (K.ssz e.1) (K.ssz (p.1, []) * K.ldim L) (K.xsz p.2) (K.xsz p.2) e.2 (fid (K.xsz p.2)))
        (fkron (K.ssz (p.1, [])) (K.ssz (p.1, [])) (K.ldim L * K.xsz p.2) (K.xsz p.2 * K.ldim L)
          (fid (K.ssz (p.1, []))) (K.cfront L p.2)))

/-- One step of an encoding: append the wire `L` to every part. -/
def encStep (src : ℕ) (parts : List (Std × FM)) (L : Lt) : List (Std × FM) :=
  parts.flatMap fun e => (K.app e.1 L).map fun f =>
    (f.1, fmul (K.ssz f.1) (K.ssz e.1 * K.ldim L) (src * K.ldim L) f.2
      (fkron (K.ssz e.1) src (K.ldim L) (K.ldim L) e.2 (fid (K.ldim L))))

/-- **The encoding `enc_{i;X}`** of a string `X` starting from the remainder `R_i`, by its parts
`R_i X → R_j B`: the wires of `X` appended one at a time. -/
def encFrom (i : Option ℕ) : List Lt → List (Std × FM)
  | X => (List.range X.length).foldl
      (fun parts k => K.encStep (K.ssz (i, []) * K.sz (X.take k)) parts (X.getD k (Lt.ex false)))
      [((i, []), fid (K.ssz (i, [])))]

/-- **The encoding `enc_X`** of a string, from the empty remainder. -/
def enc (X : List Lt) : List (Std × FM) := K.encFrom none X

/-! ### The generators -/

/-- **The generators** `(X, Y, g)` of the calculus before adjoints: the cups, the exchanges, the
further tensors, the listed maps, the passages and the parts of the comparisons. -/
def gens0 : List (List Lt × List Lt × FM) :=
  [([], [Lt.ex false, Lt.ex true], K.cup false), ([], [Lt.ex true, Lt.ex false], K.cup true)] ++
  ([false, true].flatMap fun b => [false, true].map fun b' => ([Lt.ex b, Lt.ex b'], [Lt.ex b', Lt.ex b], K.exch b b')) ++
  K.ftens.map (fun t => (t.1.map Lt.ex, t.2.1.map Lt.ex, t.2.2)) ++
  K.lmaps.map (fun b => (stdL (b.1, b.2.1), stdL (b.2.2.1, []), b.2.2.2)) ++
  ((List.range K.nRem).flatMap fun l => [false, true].map fun b => ([Lt.ex b, Lt.rem l], [Lt.rem l, Lt.ex b], K.pass b l)) ++
  ((List.range K.nRem).flatMap fun l => (List.range K.nRem).flatMap fun l' =>
    (K.cmp l l').map fun e => ([Lt.rem l, Lt.rem l'], stdL e.1, e.2))

/-- **The generators** with their adjoints. -/
def gens : List (List Lt × List Lt × FM) :=
  K.gens0 ++ K.gens0.map fun g => (g.2.1, g.1, K.ad g.2.1 g.1 g.2.2)

/-- The maps of the cups, the exchanges and the further tensors, as maps `R_0 U → R_0 U'`, for (H3). -/
def symGens0 : List (List Bool × List Bool × FM) :=
  [([], [false, true], K.cup false), ([], [true, false], K.cup true)] ++
  ([false, true].flatMap fun b => [false, true].map fun b' => ([b, b'], [b', b], K.exch b b')) ++ K.ftens

/-! ### (M4) The computed lists and the spaces `𝔈` -/

/-- The letter number of an exchangeable wire: `0` for `𝒳`, `1` for `𝒳^∨`. -/
def bnum (b : Bool) : ℕ := if b then 1 else 0

/-- The word tokens of a string of exchangeable wires. -/
def wtok (U : List Bool) : List ℕ := encW (Bal.canonL (U.map bnum))

/-- **The integer shape of the exchangeable wires**: the two letters `𝒳, 𝒳^∨` with their dimensions,
the cups first and the further tensors with their strings, as the symmetric part of a shape. -/
def intShape : Bal.Shape :=
  ([K.dX false, K.dX true], 2, [], [], [], [], [],
    (wtok [], wtok [false, true], 0) :: (wtok [], wtok [true, false], 0) :: K.ftens.map (fun t => (wtok t.1, wtok t.2.1, 0)),
    [], [], [], 1, [], [])

/-- **The list of Lemma 43.1 for the strings `U, U'`**, computed from the integers of (M2): the
universal diagram list of the integer shape. -/
def m4List (U U' : List Bool) : List (List ℕ) := K.intShape.univQ (wtok U) (wtok U')

/-- The dimension of a word in the letter numbers `0` (`𝒳`) and `1` (`𝒳^∨`). -/
def wsz : Word ℕ → ℕ
  | .empty => 1
  | .letter c => if c = 0 then K.dX false else if c = 1 then K.dX true else 0
  | .tensor U V => wsz U * wsz V

/-- **The symmetric generator numbered `k`** in the order of the integer shape: the cups, the further
tensors, then the exchanges `(a, b)` at `2 a + b`. -/
def symGen (k : ℕ) : Option (Word ℕ × Word ℕ × FM) :=
  if k = 0 then some (.empty, .tensor (.letter 0) (.letter 1), K.cup false)
  else if k = 1 then some (.empty, .tensor (.letter 1) (.letter 0), K.cup true)
  else if h : k - 2 < K.ftens.length then
    some (decW (wtok (K.ftens[k - 2]).1), decW (wtok (K.ftens[k - 2]).2.1), (K.ftens[k - 2]).2.2)
  else if k - 2 - K.ftens.length < 4 then
    let j := k - 2 - K.ftens.length
    some (.tensor (.letter (j / 2)) (.letter (j % 2)), .tensor (.letter (j % 2)) (.letter (j / 2)),
      K.exch (decide (j / 2 = 1)) (decide (j % 2 = 1)))
  else none

/-- A word annotation read through the two exchangeable wires: the letters `0` (`𝒳`) and `1` (`𝒳^∨`)
are kept, every other letter is read as the empty string. -/
def sw (W : Word ℕ) : Word ℕ := Bal.wdec (fun c => if c < 2 then some c else none) W

/-- **The value of a diagram expression** in the cups, the exchanges and the further tensors, when it
is well typed: its source and target words and its matrix. The words of identities and coherence maps
are read through the two exchangeable wires (`sw`). -/
def tval : UTm → Option (Word ℕ × Word ℕ × FM)
  | .id W => some (sw W, sw W, fid (K.wsz (sw W)))
  | .comp f g => match tval f, tval g with
    | some (U, V, F), some (V', W, G) => if V = V' then some (U, W, fmul (K.wsz W) (K.wsz V) (K.wsz U) G F) else none
    | _, _ => none
  | .tensor f g => match tval f, tval g with
    | some (U, V, F), some (U', V', G) =>
      some (.tensor U U', .tensor V V', fkron (K.wsz V) (K.wsz U) (K.wsz V') (K.wsz U') F G)
    | _, _ => none
  | .adj f => (tval f).map fun r => (r.2.1, r.1, fadj (K.wsz r.2.1) (K.wsz r.1) r.2.2)
  | .assoc U V W => some (.tensor (.tensor (sw U) (sw V)) (sw W), .tensor (sw U) (.tensor (sw V) (sw W)),
      fid (K.wsz (sw U) * K.wsz (sw V) * K.wsz (sw W)))
  | .assocI U V W => some (.tensor (sw U) (.tensor (sw V) (sw W)), .tensor (.tensor (sw U) (sw V)) (sw W),
      fid (K.wsz (sw U) * K.wsz (sw V) * K.wsz (sw W)))
  | .lu U => some (.tensor .empty (sw U), sw U, fid (K.wsz (sw U)))
  | .luI U => some (sw U, .tensor .empty (sw U), fid (K.wsz (sw U)))
  | .ru U => some (.tensor (sw U) .empty, sw U, fid (K.wsz (sw U)))
  | .ruI U => some (sw U, .tensor (sw U) .empty, fid (K.wsz (sw U)))
  | .gen k => K.symGen k

/-- The values of the listed expressions of a token list between the strings `U, U'`. -/
def lval (U U' : List Bool) (t : List ℕ) : Set FM :=
  {F | ∃ e, decT t = some e ∧ K.tval e = some (decW (wtok U), decW (wtok U'), F)}

/-- **The space `𝔈(U, U')`**: the span of the values of the list of (M4). -/
def Ex (U U' : List Bool) : Submodule ℂ FM :=
  Submodule.span ℂ (⋃ t ∈ K.m4List U U', K.lval U U' t)

/-- **The space `ctx(R_i U, R_{i'} U')`** of (43.ctx): the sum over the listed maps `b : R_i B_b →
R_{i'}` of `(b ⊗ 1_{U'}) (1_{R_i} ⊗ 𝔈(U, B_b U'))`. -/
def ctx (p p' : Std) : Submodule ℂ FM :=
  Submodule.span ℂ {h | ∃ b ∈ K.lmaps, b.1 = p.1 ∧ b.2.2.1 = p'.1 ∧ ∃ f ∈ K.Ex p.2 (b.2.1 ++ p'.2),
    h = fmul (K.ssz p') (K.ssz (p.1, b.2.1 ++ p'.2)) (K.ssz p)
      (fkron (K.ssz (b.2.2.1, [])) (K.ssz (p.1, b.2.1)) (K.xsz p'.2) (K.xsz p'.2) b.2.2.2 (fid (K.xsz p'.2)))
      (fkron (K.ssz (p.1, [])) (K.ssz (p.1, [])) (K.xsz (b.2.1 ++ p'.2)) (K.xsz p.2) (fid (K.ssz (p.1, []))) f)}

/-- **A map between sums of standard strings lies in `ctx`**: every part `E'_{p'} g E_p^*` between a
part `E_p` of the source and a part `E'_{p'}` of the target. -/
def InCtx (srcParts tgtParts : List (Std × FM)) (n m : ℕ) (g : FM) : Prop :=
  ∀ e ∈ srcParts, ∀ e' ∈ tgtParts,
    fmul (K.ssz e'.1) m (K.ssz e.1) e'.2 (fmul m n (K.ssz e.1) g (fadj (K.ssz e.1) n e.2)) ∈ K.ctx e.1 e'.1

/-! ### The identities of (M2) and the memberships (H1) to (H3) -/

/-- The juxtaposition with an identity of a string of exchangeable wires on the right. -/
def jxR (w' w : List Lt) (U : List Bool) (f : FM) : FM := K.jx w' w (U.map Lt.ex) (U.map Lt.ex) f (K.one (U.map Lt.ex))

/-- The juxtaposition with an identity of a string on the left. -/
def jxL (Z w' w : List Lt) (f : FM) : FM := K.jx Z Z w' w (K.one Z) f

/-- **The relations of exchangeable wires** (Section 43.2): the two zigzag identities; the exchanges
are unitary involutions, satisfy the relation of three wires and carry one cup to the other; each of
the two wires is moved through every further tensor, every cup and their adjoints by exchanges. -/
structure ExRel : Prop where
  /-- The two wires are dual to each other, of one dimension. -/
  dim : K.dX false = K.dX true
  zig : K.cp [.ex false] [.ex false, .ex true, .ex false] [.ex false]
      (K.jxL [.ex false] [] [.ex true, .ex false] (K.ad [.ex true, .ex false] [] (K.cup true)))
      (K.jx [.ex false, .ex true] [] [.ex false] [.ex false] (K.cup false) (K.one [.ex false])) = K.one [.ex false]
  zag : K.cp [.ex true] [.ex true, .ex false, .ex true] [.ex true]
      (K.jxL [.ex true] [] [.ex false, .ex true] (K.ad [.ex false, .ex true] [] (K.cup false)))
      (K.jx [.ex true, .ex false] [] [.ex true] [.ex true] (K.cup true) (K.one [.ex true])) = K.one [.ex true]
  unitary : ∀ b b', K.cp [.ex b, .ex b'] [.ex b', .ex b] [.ex b, .ex b']
      (K.ad [.ex b', .ex b] [.ex b, .ex b'] (K.exch b b')) (K.exch b b') = K.one [.ex b, .ex b']
  invol : ∀ b b', K.cp [.ex b, .ex b'] [.ex b', .ex b] [.ex b, .ex b'] (K.exch b' b) (K.exch b b') =
      K.one [.ex b, .ex b']
  three : ∀ b₁ b₂ b₃,
      K.cp [.ex b₃, .ex b₂, .ex b₁] [.ex b₂, .ex b₃, .ex b₁] [.ex b₁, .ex b₂, .ex b₃]
        (K.jxR [.ex b₃, .ex b₂] [.ex b₂, .ex b₃] [b₁] (K.exch b₂ b₃))
        (K.cp [.ex b₂, .ex b₃, .ex b₁] [.ex b₂, .ex b₁, .ex b₃] [.ex b₁, .ex b₂, .ex b₃]
          (K.jxL [.ex b₂] [.ex b₃, .ex b₁] [.ex b₁, .ex b₃] (K.exch b₁ b₃))
          (K.jxR [.ex b₂, .ex b₁] [.ex b₁, .ex b₂] [b₃] (K.exch b₁ b₂))) =
      K.cp [.ex b₃, .ex b₂, .ex b₁] [.ex b₃, .ex b₁, .ex b₂] [.ex b₁, .ex b₂, .ex b₃]
        (K.jxL [.ex b₃] [.ex b₂, .ex b₁] [.ex b₁, .ex b₂] (K.exch b₁ b₂))
        (K.cp [.ex b₃, .ex b₁, .ex b₂] [.ex b₁, .ex b₃, .ex b₂] [.ex b₁, .ex b₂, .ex b₃]
          (K.jxR [.ex b₃, .ex b₁] [.ex b₁, .ex b₃] [b₂] (K.exch b₁ b₃))
          (K.jxL [.ex b₁] [.ex b₃, .ex b₂] [.ex b₂, .ex b₃] (K.exch b₂ b₃)))
  cups : K.cp [.ex true, .ex false] [.ex false, .ex true] [] (K.exch false true) (K.cup false) = K.cup true
  moves : ∀ t ∈ K.symGens0, ∀ b,
      K.cp (t.2.1.map Lt.ex ++ [.ex b]) (.ex b :: t.2.1.map Lt.ex) (.ex b :: t.1.map Lt.ex)
        (K.cthrough b (t.2.1.map Lt.ex)) (K.jxL [.ex b] (t.2.1.map Lt.ex) (t.1.map Lt.ex) t.2.2) =
      K.cp (t.2.1.map Lt.ex ++ [.ex b]) (t.1.map Lt.ex ++ [.ex b]) (.ex b :: t.1.map Lt.ex)
        (K.jx (t.2.1.map Lt.ex) (t.1.map Lt.ex) [.ex b] [.ex b] t.2.2 (K.one [.ex b])) (K.cthrough b (t.1.map Lt.ex)) ∧
      K.cp (t.1.map Lt.ex ++ [.ex b]) (.ex b :: t.1.map Lt.ex) (.ex b :: t.2.1.map Lt.ex)
        (K.cthrough b (t.1.map Lt.ex))
        (K.jxL [.ex b] (t.1.map Lt.ex) (t.2.1.map Lt.ex) (K.ad (t.2.1.map Lt.ex) (t.1.map Lt.ex) t.2.2)) =
      K.cp (t.1.map Lt.ex ++ [.ex b]) (t.2.1.map Lt.ex ++ [.ex b]) (.ex b :: t.2.1.map Lt.ex)
        (K.jx (t.1.map Lt.ex) (t.2.1.map Lt.ex) [.ex b] [.ex b] (K.ad (t.2.1.map Lt.ex) (t.1.map Lt.ex) t.2.2)
          (K.one [.ex b])) (K.cthrough b (t.2.1.map Lt.ex))

/-- **The identities of the remainders**: the identities of the remainders are listed maps, the
passages are unitary and the comparisons are isometries. -/
structure RemRel : Prop where
  ids : ∀ i : Option ℕ, (∀ l, i = some l → l < K.nRem) → (i, [], i, K.one (stdL (i, []))) ∈ K.lmaps
  pass : ∀ b, ∀ l < K.nRem,
    K.cp [.ex b, .rem l] [.rem l, .ex b] [.ex b, .rem l] (K.ad [.rem l, .ex b] [.ex b, .rem l] (K.pass b l))
      (K.pass b l) = K.one [.ex b, .rem l] ∧
    K.cp [.rem l, .ex b] [.ex b, .rem l] [.rem l, .ex b] (K.pass b l)
      (K.ad [.rem l, .ex b] [.ex b, .rem l] (K.pass b l)) = K.one [.rem l, .ex b]
  cmp : ∀ l < K.nRem, ∀ l' < K.nRem,
    ((K.cmp l l').map fun e => K.cp [.rem l, .rem l'] (stdL e.1) [.rem l, .rem l']
      (K.ad (stdL e.1) [.rem l, .rem l'] e.2) e.2).sum = K.one [.rem l, .rem l']

/-- **The memberships (H1)** of Lemma 43.2: for listed maps `b, b'` that can be composed, `b^*` and
`b'(b ⊗ 1)` lie in `ctx`. -/
def H1 : Prop :=
  (∀ b ∈ K.lmaps, K.ad (stdL (b.2.2.1, [])) (stdL (b.1, b.2.1)) b.2.2.2 ∈ K.ctx (b.2.2.1, []) (b.1, b.2.1)) ∧
  ∀ b ∈ K.lmaps, ∀ b' ∈ K.lmaps, b'.1 = b.2.2.1 →
    K.cp (stdL (b'.2.2.1, [])) (stdL (b'.1, b'.2.1)) (stdL (b.1, b.2.1 ++ b'.2.1)) b'.2.2.2
      (K.jxR (stdL (b.2.2.1, [])) (stdL (b.1, b.2.1)) b'.2.1 b.2.2.2) ∈ K.ctx (b.1, b.2.1 ++ b'.2.1) (b'.2.2.1, [])

/-- The remainders: `R_0` and `R_1, …, R_n`. -/
def rems : List (Option ℕ) := none :: (List.range K.nRem).map some

/-- **The memberships (H2)** of Lemma 43.2: for every generator `g : X → Y`, each exchangeable wire
passes it, and `enc_{i;Y} (1_{R_i} ⊗ g) enc_{i;X}^*` lies in `ctx` for every remainder `R_i`. -/
def H2 : Prop :=
  ∀ g ∈ K.gens,
    (∀ b, K.cp (g.2.1 ++ [.ex b]) (.ex b :: g.2.1) (.ex b :: g.1) (K.cthrough b g.2.1) (K.jxL [.ex b] g.2.1 g.1 g.2.2) =
      K.cp (g.2.1 ++ [.ex b]) (g.1 ++ [.ex b]) (.ex b :: g.1) (K.jx g.2.1 g.1 [.ex b] [.ex b] g.2.2 (K.one [.ex b]))
        (K.cthrough b g.1)) ∧
    ∀ i ∈ K.rems, K.InCtx (K.encFrom i g.1) (K.encFrom i g.2.1) (K.ssz (i, []) * K.sz g.1) (K.ssz (i, []) * K.sz g.2.1)
      (fkron (K.ssz (i, [])) (K.ssz (i, [])) (K.sz g.2.1) (K.sz g.1) (fid (K.ssz (i, []))) g.2.2)

/-- **The memberships (H3)** of Lemma 43.2: for every map `g : R_i U → R_{i'} U'` that is a listed map
or one of the cups, exchanges and further tensors, and every remainder `R_l`, the map
`app_{i'U'}(R_l) (g ⊗ 1_{R_l}) app_{iU}(R_l)^*` lies in `ctx`. At the empty remainder `R_0` appending is
the identity and the membership reads `g ∈ ctx`. -/
def H3 : Prop :=
  ∀ g ∈ (K.lmaps.map fun b => ((b.1, b.2.1), (b.2.2.1, ([] : List Bool)), b.2.2.2)) ++
      K.symGens0.map (fun t => (((none : Option ℕ), t.1), ((none : Option ℕ), t.2.1), t.2.2)),
    g.2.2 ∈ K.ctx g.1 g.2.1 ∧ ∀ l < K.nRem, K.InCtx (K.app g.1 (.rem l)) (K.app g.2.1 (.rem l)) (K.ssz g.1 * K.remDim l)
      (K.ssz g.2.1 * K.remDim l)
      (fkron (K.ssz g.2.1) (K.ssz g.1) (K.remDim l) (K.remDim l) g.2.2 (fid (K.remDim l)))

/-- **The data are typed**: the remainders named by the listed maps and by the parts of the comparisons
are remainders of the list. -/
structure WF : Prop where
  lmaps : ∀ b ∈ K.lmaps, (∀ l, b.1 = some l → l < K.nRem) ∧ ∀ l, b.2.2.1 = some l → l < K.nRem
  cmp : ∀ l < K.nRem, ∀ l' < K.nRem, ∀ e ∈ K.cmp l l', ∀ j, e.1.1 = some j → j < K.nRem

/-- **The integer shape is a symmetric shape**, so that the lists of (M4) are the universal lists of
Lemma 43.1 (and not the empty default), when the two exchangeable wires have one dimension. -/
theorem intShape_symShapeOK (h : K.dX false = K.dX true) : K.intShape.SymShapeOK := by
  refine ⟨rfl, by simp [intShape, Bal.Shape.symGens], ?_, ?_, ?_⟩
  · simpa [intShape, Bal.Shape.dim, Bal.Shape.dims] using h
  · simp [intShape, Bal.Shape.allSym, Bal.Shape.symGens, wtok, bnum, Bal.canonL, decW_encW, Univ.wB, Bal.wdec, Univ.lb]
  · simp [intShape, Bal.Shape.allSym, Bal.Shape.symGens, wtok, bnum, Bal.canonL, decW_encW, Univ.wB, Bal.wdec, Univ.lb]

end Calc

/-! ### (M3) The encoding of the colour wire, and the certificate -/

/-- **The data (M3)**: the string `X_C` of the colour wire with `J_C : C → X_C`; the left inverses
`M_{T_a}` and `M_{CC}`; and the maps of the coefficients and of the cup, between the corresponding
strings `X_T = X_C^{len T}`. -/
structure Enc where
  /-- The string `X_C`. -/
  XC : List Lt
  /-- The map `J_C : C → X_C`. -/
  JC : FM
  /-- The left inverse `M_{T_a}` of `J_{T_a}`. -/
  MT : ℕ → FM
  /-- The left inverse `M_{CC}` of `J_{CC}`. -/
  Mcc : FM
  /-- The maps of the coefficients `c1 k a`, `c1one a`, `c1cup a`, `c2 a a' b`, `c3 a b`. -/
  f1 : ℕ → ℕ → FM
  f1one : ℕ → FM
  f1cup : ℕ → FM
  f2 : ℕ → ℕ → ℕ → FM
  f3 : ℕ → ℕ → FM
  /-- The map of the cup of the colour wire. -/
  fcup : FM

/-- **A certificate of the case** (Section 43.3): (M1) to (M3), and (M4) computed. -/
structure Cert (q : ℕ) (giv : List (ℕ × FM)) where
  /-- (M1) -/
  P : Reps q giv
  /-- (M2) -/
  K : Calc
  /-- (M3) -/
  E : Enc

namespace Cert

variable {q : ℕ} {giv : List (ℕ × FM)} (Z : Cert q giv)

/-- The string `X_T` of the string `T = C^n`. -/
def XT (n : ℕ) : List Lt := (List.replicate n Z.E.XC).flatten

/-- The dimension of `X_C`. -/
def xc : ℕ := Z.K.sz Z.E.XC

/-- **The map `J_T = J_C^{⊗ n}`** of the string `C^n`. -/
def JT (n : ℕ) : FM := kpow Z.xc q Z.E.JC n

/-- **The pairs of (M3)**: `(n, n', f, t)` with `t : C^n → C^{n'}` a coefficient or the cup and `f` its
map `X_{C^n} → X_{C^{n'}}`. -/
def pairs : List (ℕ × ℕ × FM × FM) :=
  ((List.range giv.length).flatMap fun k => (List.range Z.P.N).map fun a =>
    (Z.P.len a, (giv.getD k (0, 0)).1, Z.E.f1 k a, Z.P.c1 k a)) ++
  ((List.range Z.P.N).map fun a => (Z.P.len a, 0, Z.E.f1one a, Z.P.c1one a)) ++
  ((List.range Z.P.N).map fun a => (Z.P.len a, 2, Z.E.f1cup a, Z.P.c1cup a)) ++
  ((List.range Z.P.N).flatMap fun a => (List.range Z.P.N).flatMap fun a' => (List.range Z.P.N).map fun b =>
    (Z.P.len b, Z.P.len a + Z.P.len a', Z.E.f2 a a' b, Z.P.c2 a a' b)) ++
  ((List.range Z.P.N).flatMap fun a => (List.range Z.P.N).map fun b =>
    (Z.P.len b, Z.P.len a + 2, Z.E.f3 a b, Z.P.c3 a b)) ++
  [(0, 2, Z.E.fcup, cupC q)]

/-- **The identities of (M3)**: the two equations of Lemma 43.3 for each pair, `f J_X = J_Y t` and
`f^* J_Y = J_X t^*`; and `M_T J_T = 1` for each left inverse. -/
structure EncRel : Prop where
  intw : ∀ e ∈ Z.pairs,
    fmul (Z.xc ^ e.2.1) (Z.xc ^ e.1) (q ^ e.1) e.2.2.1 (Z.JT e.1) =
      fmul (Z.xc ^ e.2.1) (q ^ e.2.1) (q ^ e.1) (Z.JT e.2.1) e.2.2.2 ∧
    fmul (Z.xc ^ e.1) (Z.xc ^ e.2.1) (q ^ e.2.1) (fadj (Z.xc ^ e.2.1) (Z.xc ^ e.1) e.2.2.1) (Z.JT e.2.1) =
      fmul (Z.xc ^ e.1) (q ^ e.1) (q ^ e.2.1) (Z.JT e.1) (fadj (q ^ e.2.1) (q ^ e.1) e.2.2.2)
  leftT : ∀ a < Z.P.N, fmul (q ^ Z.P.len a) (Z.xc ^ Z.P.len a) (q ^ Z.P.len a) (Z.E.MT a) (Z.JT (Z.P.len a)) =
    fid (q ^ Z.P.len a)
  leftCC : fmul (q ^ 2) (Z.xc ^ 2) (q ^ 2) Z.E.Mcc (Z.JT 2) = fid (q ^ 2)
  /-- The encoding of each map of (M3) lies in `ctx`. -/
  mem : ∀ e ∈ Z.pairs, Z.K.InCtx (Z.K.enc (Z.XT e.1)) (Z.K.enc (Z.XT e.2.1)) (Z.xc ^ e.1) (Z.xc ^ e.2.1) e.2.2.1

/-- **The identities of the certificate**, with the typing of the data: the string `X_C` consists of
remainders of the list and exchangeable wires. -/
structure Holds : Prop where
  wf : Z.K.WF
  wfXC : ∀ l, Lt.rem l ∈ Z.E.XC → l < Z.K.nRem
  reps : Z.P.Holds
  exRel : Z.K.ExRel
  remRel : Z.K.RemRel
  encRel : Z.EncRel
  h1 : Z.K.H1
  h2 : Z.K.H2
  h3 : Z.K.H3

/-- **The certified space** (43.certified): the span of `M_{CC} enc^* h enc J_{T_a} r_a` over the
representatives `a`, the parts of the encodings of `X_{T_a}` and of `X_{CC}`, and `h` in the space
`ctx` between their standard strings. A space of vectors on `C C`. -/
def V : Submodule ℂ FM :=
  Submodule.span ℂ {v | ∃ a < Z.P.N, ∃ e ∈ Z.K.enc (Z.XT (Z.P.len a)), ∃ e' ∈ Z.K.enc (Z.XT 2),
    ∃ h ∈ Z.K.ctx e.1 e'.1,
      v = fmul (q ^ 2) (Z.xc ^ 2) 1 Z.E.Mcc
        (fmul (Z.xc ^ 2) (Z.K.ssz e'.1) 1 (fadj (Z.K.ssz e'.1) (Z.xc ^ 2) e'.2)
          (fmul (Z.K.ssz e'.1) (Z.K.ssz e.1) 1 h
            (fmul (Z.K.ssz e.1) (Z.xc ^ Z.P.len a) 1 e.2
              (fmul (Z.xc ^ Z.P.len a) (q ^ Z.P.len a) 1 (Z.JT (Z.P.len a)) (Z.P.r a)))))}

/-- **The head–tail test**: the two entries of every pair agree on every vector of the certified
space. -/
def HeadTail (pairs : List ((ℕ × ℕ) × (ℕ × ℕ))) : Prop :=
  ∀ v ∈ Z.V, ∀ pr ∈ pairs, v pr.1.1 pr.1.2 = v pr.2.1 pr.2.2

/-- **The sentence of the certificate** at `k` twin classes and the period `ℓ`: its identities hold and
the head–tail differences vanish on its certified space, at all head and tail index pairs of all
assignments (`mixedPairs k (mixedPrefix ℓ)`, Theorem 41.3), the colours of `C` being the tuples of
classes at the `mixedPrefix ℓ + 1` digits of the exponent list `mixedList ℓ`. -/
def Sentence (k ℓ : ℕ) : Prop :=
  Z.Holds ∧ Z.HeadTail (SymPlGH.Decision.Compile.Bal.mixedPairs k (SymPlGH.Decision.Arithmetic.mixedPrefix ℓ))

end Cert

end SymPlGH.Paper.OddMomentCertificate
