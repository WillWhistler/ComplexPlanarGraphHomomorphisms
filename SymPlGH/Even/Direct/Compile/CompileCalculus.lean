module

public import SymPlGH.Even.Direct.Compile.CompileShapes

/-!
# The expansion of a compressed expression read on index lists

Lemmas 14.20 and 14.23 (the value of a term as a matrix on index
lists) and Lemma 14.34 (the expansion of the hierarchy into a plane expression
over the datum).

A coordinate of a word of datum letters is read as the list of its indices (`idxList`). A plane
expression over the datum **is given by** a function of two index lists (`MapRep`) when its entries
are the values of the function at the index lists of the coordinates. A compressed expression
**denotes** such a function between two words (`Denotes`) when its expansion is defined, has these
words, and is given by the function. The rules for the constructors are those of the value of a
term of the word program (`Expr.eval`, Program.lean): composition sums over the middle word,
tensor products split the index lists, identities compare them; coupons, table coupons and the
genuine cups and caps of words are given by their own functions.

When the datum letter of every letter of a word has the dimension of the letter in the table
(`Fits`), the sum over the coordinates is the sum `sumOver` over the assignments of the word
(`sum_idxList`), and the index lists of the coordinates are exactly the assignments
(`valid_idxList`, `exists_idxList`).

`wordCup`, `wordCap`: the genuine cup `1 → W Wᵛ` and cap `Wᵛ W → 1` of a word, nested from the cups
and caps of its letters; they are given by the functions of `Expr.eval` on `.cup` and `.cap`
(`mapRep_wordCup`, `mapRep_wordCap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

section Index

variable {n : ℕ} (dim : Fin n → ℕ)

/-- The index list of a coordinate of a word. -/
def idxList : ∀ w : List (Fin n), WordIdx dim w → List ℕ
  | [], _ => []
  | _ :: w, y => y.1.val :: idxList w y.2

/-- The index list of a word index has the length of the word. -/
theorem length_idxList : ∀ (w : List (Fin n)) (y : WordIdx dim w), (idxList dim w y).length = w.length
  | [], _ => rfl
  | _ :: w, y => by simp [idxList, length_idxList w]

/-- The index list on a concatenation is the concatenation of the index lists of the two parts. -/
theorem idxList_append : ∀ (u v : List (Fin n)) (y : WordIdx dim (u ++ v)),
    idxList dim (u ++ v) y = idxList dim u (appendEquiv dim u v y).1 ++ idxList dim v (appendEquiv dim u v y).2
  | [], _, _ => rfl
  | b :: u, v, y => by
    change idxList dim (b :: (u ++ v)) y = _
    simp only [idxList, idxList_append u v]
    rfl

/-- Index lists determine the word index. -/
theorem idxList_injective : ∀ (w : List (Fin n)) {y y' : WordIdx dim w},
    idxList dim w y = idxList dim w y' → y = y'
  | [], _, _, _ => rfl
  | _ :: w, y, y', h => by
    simp only [idxList, List.cons.injEq] at h
    exact Prod.ext (Fin.ext h.1) (idxList_injective w h.2)

/-- Two word indices are equal exactly when their index lists are. -/
theorem idxList_eq_iff (w : List (Fin n)) (y y' : WordIdx dim w) :
    idxList dim w y = idxList dim w y' ↔ y = y' :=
  ⟨idxList_injective dim w,fun h => h ▸ rfl⟩

variable (lo : Letter → Fin n) (D : ℕ → ℕ)

/-- The datum letters of a word have the dimensions of its letters. -/
def Fits (W : Word) : Prop := ∀ a ∈ W, dim (lo a) = D a.1

variable {dim lo D}

/-- Fitting words are closed under concatenation. -/
theorem Fits.append {U V : Word} (hU : Fits dim lo D U) (hV : Fits dim lo D V) : Fits dim lo D (U ++ V) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hU a h
  · exact hV a h

/-- The left part of a fitting concatenation fits. -/
theorem Fits.left {U V : Word} (h : Fits dim lo D (U ++ V)) : Fits dim lo D U :=
  fun a ha => h a (List.mem_append_left V ha)

/-- The right part of a fitting concatenation fits. -/
theorem Fits.right {U V : Word} (h : Fits dim lo D (U ++ V)) : Fits dim lo D V :=
  fun a ha => h a (List.mem_append_right U ha)

/-- The dual of a fitting word fits. -/
theorem Fits.dualWord {W : Word} (h : Fits dim lo D W) (flip : ∀ a ∈ W, dim (lo (a.1,!a.2)) = dim (lo a)) :
    Fits dim lo D (WordNode.dualWord W) := by
  intro a ha
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
  obtain ⟨b,hb,rfl⟩ := ha
  rw [flip b hb]
  exact h b hb

/-- The index list of a fitting word is a valid assignment. -/
theorem valid_idxList : ∀ (W : Word), Fits dim lo D W → ∀ y : WordIdx dim (W.map lo),
    Valid D W (idxList dim (W.map lo) y)
  | [], _, _ => List.Forall₂.nil
  | a :: W, h, y => by
    obtain ⟨i,y'⟩ := (y : Fin (dim (lo a)) × WordIdx dim (W.map lo))
    show Valid D (a :: W) (i.val :: idxList dim (W.map lo) y')
    refine List.Forall₂.cons ?_ (valid_idxList W (fun b hb => h b (List.mem_cons_of_mem a hb)) y')
    have hi := i.isLt
    have := h a List.mem_cons_self
    omega

/-- Every valid assignment of a fitting word is an index list. -/
theorem exists_idxList : ∀ (W : Word), Fits dim lo D W → ∀ l : List ℕ, Valid D W l →
    ∃ y : WordIdx dim (W.map lo), idxList dim (W.map lo) y = l
  | [], _, _, v => by
    cases v
    exact ⟨(),rfl⟩
  | a :: W, h, b :: l, List.Forall₂.cons hi v => by
    obtain ⟨y,hy⟩ := exists_idxList W (fun b hb => h b (List.mem_cons_of_mem a hb)) l v
    have hb : b < dim (lo a) := by
      have := h a List.mem_cons_self
      simp only at hi
      omega
    refine ⟨((⟨b,hb⟩ : Fin (dim (lo a))),y),?_⟩
    show b :: idxList dim (W.map lo) y = b :: l
    rw [hy]

private theorem sum_fin_congr {K : Type} [AddCommMonoid K] {m m' : ℕ} (h : m = m') (f : ℕ → K) :
    ∑ i : Fin m, f i.val = ∑ i : Fin m', f i.val := by
  subst h
  rfl

/-- **The sum over the coordinates of a fitting word is the sum over its assignments.** -/
theorem sum_idxList {K : Type} [AddCommMonoid K] : ∀ (W : Word), Fits dim lo D W → ∀ H : List ℕ → K,
    ∑ y : WordIdx dim (W.map lo), H (idxList dim (W.map lo) y) = sumOver D W H
  | [], _, H => by
    change ∑ y : Unit, H [] = H []
    rw [Fintype.sum_unique]
  | a :: W, h, H => by
    change ∑ y : Fin (dim (lo a)) × WordIdx dim (W.map lo), H (y.1.val :: idxList dim (W.map lo) y.2) = _
    rw [Fintype.sum_prod_type]
    have inner : ∀ i : Fin (dim (lo a)), ∑ y : WordIdx dim (W.map lo), H (i.val :: idxList dim (W.map lo) y) =
        sumOver D W (fun l => H (i.val :: l)) :=
      fun i => sum_idxList W (fun b hb => h b (List.mem_cons_of_mem a hb)) (fun l => H (i.val :: l))
    simp only [inner]
    exact sum_fin_congr (h a List.mem_cons_self) (fun i => sumOver D W (fun l => H (i :: l)))

end Index

/-! ## Plane expressions given by functions of index lists -/

section Rep

variable {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {K : Type} [CommRing K]
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)

/-- The sum of a function over the index lists of the coordinates of a word. -/
def lsum (w : List (Fin n)) (H : List ℕ → K) : K := ∑ y : WordIdx dim w, H (idxList dim w y)

/-- **A plane expression is given by a function of index lists.** -/
def MapRep {u v : List (Fin n)} (e : OExpr S u v) (G : List ℕ → List ℕ → K) : Prop :=
  ∀ y x, SymPlGH.Evaluation.Odd.Record.Expr.value dim mat e y x = G (idxList dim v y) (idxList dim u x)

variable {dim mat}

/-- A map representation can be transported to an equal function. -/
theorem MapRep.congr {u v : List (Fin n)} {e : OExpr S u v} {G G' : List ℕ → List ℕ → K}
    (h : MapRep dim mat e G) (same : ∀ y x, G (idxList dim v y) (idxList dim u x) = G' (idxList dim v y) (idxList dim u x)) :
    MapRep dim mat e G' :=
  fun y x => (h y x).trans (same y x)

/-- The representation of a composite is the summed product of the representations of its factors. -/
theorem mapRep_comp {u v w : List (Fin n)} {f : OExpr S u v} {g : OExpr S v w} {Gf Gg : List ℕ → List ℕ → K}
    (hf : MapRep dim mat f Gf) (hg : MapRep dim mat g Gg) :
    MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.comp f g) fun o i => lsum dim v fun m => Gg o m * Gf m i := by
  intro y x
  show (SymPlGH.Evaluation.Odd.Record.Expr.value dim mat g * SymPlGH.Evaluation.Odd.Record.Expr.value dim mat f) y x = _
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun m _ => by rw [hf, hg]

/-- The representation of a tensor is the product of the representations of its factors. -/
theorem mapRep_tensor {u v u' v' : List (Fin n)} {f : OExpr S u v} {g : OExpr S u' v'} {Gf Gg : List ℕ → List ℕ → K}
    (hf : MapRep dim mat f Gf) (hg : MapRep dim mat g Gg) :
    MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g) fun o i =>
      Gf (o.take v.length) (i.take u.length) * Gg (o.drop v.length) (i.drop u.length) := by
  intro y x
  simp only [SymPlGH.Evaluation.Odd.Record.Expr.value, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [hf, hg, idxList_append dim v v', idxList_append dim u u',List.take_left' (length_idxList dim _ _),List.take_left' (length_idxList dim _ _),
    List.drop_left' (length_idxList dim _ _),List.drop_left' (length_idxList dim _ _)]

/-- An identity is represented by the Kronecker delta. -/
theorem mapRep_id (w : List (Fin n)) :
    MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.id (S := S) w) fun o i => if o = i then 1 else 0 := by
  intro y x
  simp only [SymPlGH.Evaluation.Odd.Record.Expr.value, Matrix.one_apply, idxList_eq_iff]

/-- A read is represented by the Kronecker delta. -/
theorem mapRep_read (a : Fin n) :
    MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.read (S := S) a) fun o i => if o = i then 1 else 0 := by
  intro y x
  simp only [SymPlGH.Evaluation.Odd.Record.Expr.value, Matrix.one_apply, idxList_eq_iff]

/-- Casting the source does not change the represented map. -/
theorem mapRep_castSource {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) (G : List ℕ → List ℕ → K) :
    MapRep dim mat (castSource h e) G ↔ MapRep dim mat e G := by
  subst h
  rfl

/-- Retype the target of an expression along an equality of words. -/
def castTarget {u v v' : List (Fin n)} (h : v = v') (e : OExpr S u v) : OExpr S u v' := h ▸ e

/-- Casting the target does not change the represented map. -/
theorem mapRep_castTarget {u v v' : List (Fin n)} (h : v = v') (e : OExpr S u v) (G : List ℕ → List ℕ → K) :
    MapRep dim mat (castTarget h e) G ↔ MapRep dim mat e G := by
  subst h
  rfl

/-- Casting the target does not change the arity. -/
@[simp] theorem arity_castTarget {u v v' : List (Fin n)} (h : v = v') (e : OExpr S u v) :
    SymPlGH.Evaluation.Odd.Record.Expr.arity (castTarget h e) = SymPlGH.Evaluation.Odd.Record.Expr.arity e := by
  subst h
  rfl

end Rep

/-! ## Compressed expressions denoting functions -/

section Denotes

variable {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {K : Type} [CommRing K]
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)
  (X : CompressedExpansion S) (ws : WordProgram)

/-- **A compressed expression denotes a function between two words**: its expansion is defined,
goes from `u` to `v`, and is given by `G`. -/
def Denotes (c : CExpr S) (u v : List (Fin n)) (G : List ℕ → List ℕ → K) : Prop :=
  ∃ (e : OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws c = some (⟨u,v,e⟩,ps) ∧ MapRep dim mat e G

variable {dim mat X ws}

/-- A denotation can be transported to an equal function. -/
theorem Denotes.congr {c : CExpr S} {u v : List (Fin n)} {G G' : List ℕ → List ℕ → K}
    (h : Denotes dim mat X ws c u v G)
    (same : ∀ y x, G (idxList dim v y) (idxList dim u x) = G' (idxList dim v y) (idxList dim u x)) :
    Denotes dim mat X ws c u v G' := by
  obtain ⟨e,ps,he,rep⟩ := h
  exact ⟨e,ps,he,rep.congr same⟩

/-- The denotation of a composite is the summed product of the denotations of its factors. -/
theorem denotes_comp {c c' : CExpr S} {u v w : List (Fin n)} {Gf Gg : List ℕ → List ℕ → K}
    (hf : Denotes dim mat X ws c u v Gf) (hg : Denotes dim mat X ws c' v w Gg) :
    Denotes dim mat X ws (.comp c c') u w fun o i => lsum dim v fun m => Gg o m * Gf m i := by
  obtain ⟨e,pf,he,rf⟩ := hf
  obtain ⟨e',pg,he',rg⟩ := hg
  refine ⟨SymPlGH.Evaluation.Odd.Record.Expr.comp e e',
    pf.map (· + 1) ++ pg.map (· + (1 + SymPlGH.Evaluation.Odd.Record.Expr.arity e)),?_,mapRep_comp rf rg⟩
  simp only [CExpr.expandVars, he, he', dite_true]
  rfl

/-- The denotation of a tensor is the product of the denotations of its factors. -/
theorem denotes_tensor {c c' : CExpr S} {u v u' v' : List (Fin n)} {Gf Gg : List ℕ → List ℕ → K}
    (hf : Denotes dim mat X ws c u v Gf) (hg : Denotes dim mat X ws c' u' v' Gg) :
    Denotes dim mat X ws (.tensor c c') (u ++ u') (v ++ v') fun o i =>
      Gf (o.take v.length) (i.take u.length) * Gg (o.drop v.length) (i.drop u.length) := by
  obtain ⟨e,pf,he,rf⟩ := hf
  obtain ⟨e',pg,he',rg⟩ := hg
  refine ⟨SymPlGH.Evaluation.Odd.Record.Expr.tensor e e',
    pf.map (· + 1) ++ pg.map (· + (1 + SymPlGH.Evaluation.Odd.Record.Expr.arity e)),?_,mapRep_tensor rf rg⟩
  simp only [CExpr.expandVars, he, he']

/-- An identity denotes the Kronecker delta on its port word. -/
theorem denotes_identity (w : ℕ × Bool) :
    Denotes dim mat X ws (.identity w) ((portWordAt ws w).map X.letterOf) ((portWordAt ws w).map X.letterOf)
      fun o i => if o = i then 1 else 0 :=
  ⟨_,[],rfl,mapRep_id _⟩

/-- A read denotes the Kronecker delta. -/
theorem denotes_read (a : Fin n) :
    Denotes dim mat X ws (.read a) [a] [a] fun o i => if o = i then 1 else 0 :=
  ⟨_,[1],rfl,mapRep_read a⟩

/-- An occurrence denotes the map represented by its coupon. -/
theorem denotes_occ (k : Fin S.coupons) {G : List ℕ → List ℕ → K}
    (h : MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := S) k) G) :
    Denotes dim mat X ws (.occ k) (S.input k) (S.output k) G :=
  ⟨_,[0],rfl,h⟩

/-- A table entry denotes the map represented by its table expression. -/
theorem denotes_table (l : ℕ) (s t : ℕ × Bool)
    {e : OExpr S ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf)} {G : List ℕ → List ℕ → K}
    (he : X.table l (portWordAt ws s) (portWordAt ws t) = some e) (h : MapRep dim mat e G) :
    Denotes dim mat X ws (.table l s t) ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf) G :=
  ⟨e,[],by simp only [CExpr.expandVars, he, Option.map_some],h⟩

/-- A cup denotes the map represented by its cup expression. -/
theorem denotes_cup (w : ℕ × Bool)
    {e : OExpr S [] ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map X.letterOf)}
    {G : List ℕ → List ℕ → K} (he : X.cup (portWordAt ws w) = some e) (h : MapRep dim mat e G) :
    Denotes dim mat X ws (.cup w) [] ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map X.letterOf) G :=
  ⟨e,[],by simp only [CExpr.expandVars, he, Option.map_some],h⟩

/-- A cap denotes the map represented by its cap expression. -/
theorem denotes_cap (w : ℕ × Bool)
    {e : OExpr S ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) []}
    {G : List ℕ → List ℕ → K} (he : X.cap (portWordAt ws w) = some e) (h : MapRep dim mat e G) :
    Denotes dim mat X ws (.cap w) ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) [] G :=
  ⟨e,[],by simp only [CExpr.expandVars, he, Option.map_some],h⟩

/-- A closed compressed expression denoting `G` expands to a closed plane expression of value
`G [] []`. -/
theorem Denotes.closed {c : CExpr S} {G : List ℕ → List ℕ → K} (h : Denotes dim mat X ws c [] [] G) :
    ∃ (e : OExpr S [] []) (ps : List ℕ), CExpr.expandVars X ws c = some (⟨[],[],e⟩,ps) ∧
      SymPlGH.Evaluation.Odd.Record.Expr.value dim mat e () () = G [] [] := by
  obtain ⟨e,ps,he,rep⟩ := h
  exact ⟨e,ps,he,rep () ()⟩

end Denotes

end SymPlGH.Record.Direct
