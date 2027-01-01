module

public import SymPlGH.Decision.Even.Exist.Assembly
public import SymPlGH.Decision.Even.CertComplComp
public import SymPlGH.Decision.Branch.PrimCands

/-!
# The sorted even branch is covered by a computed list of certificates

Theorem 45.2 (the finite preprocessing selects the lists, and at finite type at least one passes by
completeness) and Theorem 42.2 (every search over shapes is bounded).

The parts of an even certificate (`EvenParts`) are a code type (`partsEquiv`), and the shape of the parts with the
further identities `moreQ` at the cyclic datum of a candidate of Theorem 11.1 is computable from the code, the parts and
the candidate (`shapeCert_computable`; the queries of the coherence diagrams are the explicit token lists of the
towers, `queriesOf_primrec`). So for a computable bound `B` the list `evenList B c` of the certificates of all parts
with code at most `B c` and all candidates of Theorem 11.1 is computable. When at every code of the sorted even branch
denoting a sheet of finite raw type some parts of code at most `B c` and some candidate pass the full check of
Theorem 11.1 and the even checks, with a true augmented sentence, the list covers the branch
(`sortedEvenCovered_of_bound`): this is the coverage `Covered (fun _ => evenSpecQ 0) (fun _ => xs) .sortedEven`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Even.Cert SymPlGH.Decision.RealTest SymPlGH.Assembly SymPlGH.Decision.Spaces
open SymPlGH.Algorithm.Language Encodable

/-! ### Computable lists -/

section Lists

/-- Mapping the first `k + 1` entries is mapping the first `k` and then entry `k` if present. -/
theorem take_succ_map {β σ : Type} (l : List β) (g : β → σ) (k : ℕ) :
    (l.take (k + 1)).map g = (l.take k).map g ++ (l[k]?.map g).toList := by
  rw [List.take_add_one, List.map_append]
  cases l[k]? <;> rfl

variable {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]

/-- **A computable map over a computable list is computable.** -/
theorem computable_list_map {f : α → List β} {g : α → β → σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).map (g a) := by
  have hstep : Computable₂ fun (a : α) (p : ℕ × List σ) => p.2 ++ (((f a)[p.1]?).map (g a)).toList := by
    have ho : Computable fun x : α × ℕ × List σ => ((f x.1)[x.2.1]?).map (g x.1) :=
      Computable.option_map (Computable.list_getElem?.comp (hf.comp Computable.fst)
        (Computable.fst.comp Computable.snd)) (hg.comp (Computable.fst.comp Computable.fst) Computable.snd)
    have ht : Computable fun x : α × ℕ × List σ => (((f x.1)[x.2.1]?).map (g x.1)).toList :=
      (Computable.option_casesOn ho (Computable.const []) (Computable.list_cons.comp Computable.snd
        (Computable.const [])).to₂).of_eq fun x => by cases ((f x.1)[x.2.1]?).map (g x.1) <;> rfl
    exact (Computable.list_append.comp (Computable.snd.comp Computable.snd) ht).to₂
  have hrec := Computable.nat_rec (f := fun a => (f a).length) (g := fun _ : α => ([] : List σ))
    (h := fun a p => p.2 ++ (((f a)[p.1]?).map (g a)).toList) (Computable.list_length.comp hf)
    (Computable.const []) hstep
  refine hrec.of_eq fun a => ?_
  have key : ∀ k, Nat.rec (motive := fun _ => List σ) ([] : List σ)
      (fun y IH => IH ++ (((f a)[y]?).map (g a)).toList) k = ((f a).take k).map (g a) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [take_succ_map, ← ih]
  rw [key, List.take_length]

/-- `List.flatMap` is computable in its arguments. -/
alias computable_list_flatMap := SymPlGH.Decision.Compile.Bal.comp_flatMap

end Lists

/-! ### The parts as a code type -/

/-- The parts of an even certificate as a tuple. -/
abbrev PartsTuple := EvenLayout × List ℕ × List ℕ × List (ℕ × ℕ × Option (List (List NumC))) ×
  List (List (List (ℕ × List ℕ × ℕ))) × List (List ℕ × List ℕ × ℕ) × List (List ℕ) × List (List ℕ)

/-- **The parts of an even certificate are a tuple of codes.** -/
def partsEquiv : EvenParts ≃ PartsTuple where
  toFun D := (D.lay, D.hdr, D.dims, D.mats, D.eblocks, D.catGens, D.actL, D.actR)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable EvenParts := Primcodable.ofEquiv PartsTuple partsEquiv

/-- The function `partsEquiv` is primitive recursive. -/
theorem partsEquiv_primrec : Primrec partsEquiv := Primrec.of_equiv

/-! ### The queries of the towers -/

/-- The tokens of the tower of `m + 1` units. -/
def towerTok (m : ℕ) : List ℕ := List.replicate (m + 1) 0 ++ List.replicate m 1

/-- The encoding of the tower word is the tower token list. -/
theorem encW_towerN : ∀ m, encW (towerN m) = towerTok m
  | 0 => rfl
  | m + 1 => by
    show encW .empty ++ encW (towerN m) ++ [1] = _
    rw [encW_towerN m]
    show [0] ++ (List.replicate (m + 1) 0 ++ List.replicate m 1) ++ [1] =
      [0] ++ List.replicate (m + 1) 0 ++ List.replicate (m + 1) 1
    rw [List.replicate_succ' (n := m) (a := 1)]
    simp only [List.append_assoc]

/-- The tokens of the diagram `tower m → 1`. -/
def collTok : ℕ → List ℕ
  | 0 => [0, 1]
  | m + 1 => ((towerTok m).map (2 * ·) ++ [13]) ++ collTok m ++ [3]

/-- The tokens of the diagram `1 → tower n`. -/
def buildTok : ℕ → List ℕ
  | 0 => [0, 1]
  | n + 1 => buildTok n ++ ((towerTok n).map (2 * ·) ++ [15]) ++ [3]

/-- The encoding of the collapse term is the collapse token list. -/
theorem encT_collapseT : ∀ m, encT (collapseT m) = collTok m
  | 0 => rfl
  | m + 1 => by
    show (encWT (towerN m) ++ [13]) ++ encT (collapseT m) ++ [3] = _
    rw [encT_collapseT m]
    simp only [encWT, encW_towerN, collTok]

/-- The encoding of the build term is the build token list. -/
theorem encT_buildT : ∀ n, encT (buildT n) = buildTok n
  | 0 => rfl
  | n + 1 => by
    show encT (buildT n) ++ (encWT (towerN n) ++ [15]) ++ [3] = _
    rw [encT_buildT n]
    simp only [encWT, encW_towerN, buildTok]

/-- The coherence query is the tower words with the collapse and build composite. -/
theorem cohQ_eq (m n : ℕ) :
    cohQ m n = (towerTok m, towerTok (n + 1), [collTok m ++ buildTok (n + 1) ++ [3]]) := by
  show (encW (towerN m), encW (towerN (n + 1)), [encT (cohT m n)]) = _
  rw [encW_towerN, encW_towerN]
  show (towerTok m, towerTok (n + 1), [encT (collapseT m) ++ encT (buildT (n + 1)) ++ [3]]) = _
  rw [encT_collapseT, encT_buildT]

/-- `List.replicate` is primitive recursive as a function of the tuple of its arguments. -/
theorem replicate_primrec (a : ℕ) : Primrec fun n : ℕ => List.replicate n a :=
  (Primrec.list_map Primrec.list_range (Primrec.const a).to₂).of_eq fun n => by
    rw [List.map_const', List.length_range]

/-- The function `towerTok` is primitive recursive. -/
theorem towerTok_primrec : Primrec towerTok :=
  Primrec.list_append.comp ((replicate_primrec 0).comp Primrec.succ) (replicate_primrec 1)

/-- Doubling every entry of `towerTok m` is primitive recursive in `m`. -/
theorem towerTok2_primrec : Primrec fun m => (towerTok m).map (2 * ·) :=
  Primrec.list_map towerTok_primrec (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂

/-- The function `collTok` is primitive recursive. -/
theorem collTok_primrec : Primrec collTok := by
  have h := Primrec.nat_rec₁ (f := fun m acc => ((towerTok m).map (2 * ·) ++ [13]) ++ acc ++ [3]) [0, 1]
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (towerTok2_primrec.comp Primrec.fst) (Primrec.const [13])) Primrec.snd) (Primrec.const [3])).to₂
  refine h.of_eq fun m => ?_
  induction m with
  | zero => rfl
  | succ m ih => simp only [collTok, ← ih]

/-- The function `buildTok` is primitive recursive. -/
theorem buildTok_primrec : Primrec buildTok := by
  have h := Primrec.nat_rec₁ (f := fun n acc => acc ++ ((towerTok n).map (2 * ·) ++ [15]) ++ [3]) [0, 1]
    (Primrec.list_append.comp (Primrec.list_append.comp Primrec.snd (Primrec.list_append.comp
      (towerTok2_primrec.comp Primrec.fst) (Primrec.const [15]))) (Primrec.const [3])).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [buildTok, ← ih]

/-- The function `cohQ` is primitive recursive. -/
theorem cohQ_primrec : Primrec₂ cohQ := by
  have h : Primrec₂ fun m n : ℕ => (towerTok m, towerTok (n + 1), [collTok m ++ buildTok (n + 1) ++ [3]]) :=
    Primrec.pair (towerTok_primrec.comp Primrec.fst) (Primrec.pair (towerTok_primrec.comp
      (Primrec.succ.comp Primrec.snd)) (Primrec.list_cons.comp (Primrec.list_append.comp
        (Primrec.list_append.comp (collTok_primrec.comp Primrec.fst) (buildTok_primrec.comp
          (Primrec.succ.comp Primrec.snd))) (Primrec.const [3])) (Primrec.const [])))
  exact h.of_eq fun m n => (cohQ_eq m n).symm

/-- The remainder count of a code list is a right fold over it. -/
theorem lcount_eq (nrem : ℕ) (l : List ℕ) :
    lcount nrem l = l.foldr (fun c n => (if c ≠ 0 ∧ c - 1 < nrem then 1 else 0) + n) 0 := by
  unfold lcount
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.filter_cons, List.foldr_cons, ← ih]
    by_cases h : c ≠ 0 ∧ c - 1 < nrem
    · simp [h, Nat.add_comm]
    · simp [h]

/-- The function `lcount` is primitive recursive. -/
theorem lcount_primrec : Primrec₂ lcount := by
  have hp : PrimrecPred fun x : ℕ × ℕ => x.2 ≠ 0 ∧ x.2 - 1 < x.1 :=
    PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp Primrec.snd (Primrec.const 0)))
      (Primrec.nat_lt.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)) Primrec.fst)
  have hi : Primrec₂ fun (nrem c : ℕ) => if c ≠ 0 ∧ c - 1 < nrem then 1 else 0 :=
    (Primrec.ite hp (Primrec.const 1) (Primrec.const 0)).to₂
  exact (Primrec.list_foldr Primrec.snd (Primrec.const 0) (Primrec.nat_add.comp
    (hi.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)).to₂).to₂.of_eq fun nrem l => (lcount_eq nrem l).symm

/-- The function `queriesOf` is primitive recursive. -/
theorem queriesOf_primrec : Primrec₂ queriesOf :=
  (Primrec.list_cons.comp (Primrec.const (cohQ 0 0)) (Primrec.list_map Primrec.snd
    (cohQ_primrec.comp (lcount_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (lcount_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).to₂)).to₂

/-! ### The shape of the parts -/

/-- The function `headerPair` is primitive recursive. -/
theorem headerPair_primrec : Primrec headerPair :=
  Primrec.pair (Primrec.list_cons.comp (Primrec.pair (Primrec.const 1) (Primrec.pair (Primrec.const 0) Primrec.id))
    (Primrec.const [])) (Primrec.list_cons.comp (Primrec.pair (Primrec.const 1) (Primrec.pair (Primrec.const 0)
      Primrec.id)) (Primrec.const []))

/-- The function `EvenParts.heads` is primitive recursive. -/
theorem heads_primrec : Primrec EvenParts.heads := by
  have hlay : Primrec fun D : EvenParts => D.lay := Primrec.fst.comp partsEquiv_primrec
  have hhdr : Primrec fun D : EvenParts => D.hdr := (Primrec.fst.comp Primrec.snd).comp partsEquiv_primrec
  exact (Primrec.list_cons.comp (headerPair_primrec.comp (Primrec.encode.comp hlay))
    (Primrec.list_map hhdr (headerPair_primrec.comp Primrec.snd).to₂)).of_eq fun _ => rfl

/-- `D.shapeWith` is primitive recursive as a function of the tuple of its arguments. -/
theorem shapeWith_primrec : Primrec₂ fun (D : EvenParts) (ex : List (List MTok × List MTok)) => D.shapeWith ex := by
  have hp : Primrec fun D : EvenParts => partsEquiv D := partsEquiv_primrec
  have hdims : Primrec fun D : EvenParts => D.dims := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp hp
  have hmats : Primrec fun D : EvenParts => D.mats :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp hp
  have hebl : Primrec fun D : EvenParts => D.eblocks :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).comp hp
  have hgen : Primrec fun D : EvenParts => D.catGens :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).comp hp
  have hactL : Primrec fun D : EvenParts => D.actL :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.snd)))))).comp hp
  have hactR : Primrec fun D : EvenParts => D.actR :=
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.snd)))))).comp hp
  have hq : Primrec fun D : EvenParts => D.queries :=
    (queriesOf_primrec.comp (Primrec.list_length.comp hdims) hgen).of_eq fun _ => rfl
  exact (Primrec.pair (hdims.comp Primrec.fst) (Primrec.pair (Primrec.const 0) (Primrec.pair (hmats.comp Primrec.fst)
    (Primrec.pair (Primrec.const []) (Primrec.pair (Primrec.const []) (Primrec.pair (Primrec.const [])
      (Primrec.pair (hebl.comp Primrec.fst) (Primrec.pair (Primrec.const []) (Primrec.pair (hgen.comp Primrec.fst)
        (Primrec.pair (hq.comp Primrec.fst) (Primrec.pair Primrec.snd (Primrec.pair (Primrec.const 1)
          (Primrec.pair (hactL.comp Primrec.fst) (hactR.comp Primrec.fst)))))))))))))).of_eq fun _ => rfl

/-- **The certificate of the parts at a candidate of Theorem 11.1**: the shape with the further identities `moreQ` at
the cyclic datum of the candidate, and the candidate. -/
def shapeCert (c : SheetCode) (D : EvenParts) (w : PrimCert) : Shape × PrimCert :=
  (D.shape moreQ c (cycOf c w), w)

/-- `shapeCert` is computable as a function of the tuple of its arguments. -/
theorem shapeCert_computable :
    Computable fun p : SheetCode × EvenParts × PrimCert => shapeCert p.1 p.2.1 p.2.2 := by
  have hlay : Primrec fun D : EvenParts => D.lay := Primrec.fst.comp partsEquiv_primrec
  have h0 : Primrec EvenParts.shape₀ := (shapeWith_primrec.comp Primrec.id heads_primrec).of_eq fun _ => rfl
  have hin : Computable fun p : SheetCode × EvenParts × PrimCert =>
      (p.1, cycOf p.1 p.2.2, p.2.1.shape₀, p.2.1.lay) :=
    Computable.pair Computable.fst (Computable.pair
      (cycOf_computable.comp Computable.fst (Computable.snd.comp Computable.snd))
      (Computable.pair (h0.to_comp.comp (Computable.fst.comp Computable.snd))
        (hlay.to_comp.comp (Computable.fst.comp Computable.snd))))
  have hm := moreQ_computable.comp hin
  have hhd := heads_primrec.to_comp.comp (Computable.fst.comp (Computable.snd (α := SheetCode)
    (β := EvenParts × PrimCert)))
  have hs := shapeWith_primrec.to_comp.comp (Computable.fst.comp (Computable.snd (α := SheetCode)
    (β := EvenParts × PrimCert))) (Computable.list_append.comp hhd hm)
  exact (Computable.pair hs (Computable.snd.comp Computable.snd)).of_eq fun _ => rfl

/-! ### The list of certificates and the coverage -/

/-- The parts with code at most `n`. -/
def partsUpTo (n : ℕ) : List EvenParts := (List.range (n + 1)).filterMap fun k => decode k

/-- The function `partsUpTo` is primitive recursive. -/
theorem partsUpTo_primrec : Primrec partsUpTo :=
  Primrec.listFilterMap (Primrec.list_range.comp Primrec.succ) (Primrec.decode.comp Primrec.snd).to₂

/-- Every parts datum with code at most `n` is listed in `partsUpTo n`. -/
theorem mem_partsUpTo {D : EvenParts} {n : ℕ} (h : encode D ≤ n) : D ∈ partsUpTo n :=
  List.mem_filterMap.2 ⟨encode D, List.mem_range.2 (Nat.lt_succ_of_le h), encodek D⟩

/-- **The listed certificates of the sorted even branch** at the bound `B`: the certificates of all parts with code at
most `B c` at all candidates of Theorem 11.1. -/
def evenList (B : SheetCode → ℕ) (c : SheetCode) : List (Shape × PrimCert) :=
  (partsUpTo (B c)).flatMap fun D => (primCands c).map fun w => shapeCert c D w

/-- `evenList` is computable in its arguments. -/
theorem evenList_computable {B : SheetCode → ℕ} (hB : Computable B) : Computable (evenList B) :=
  computable_list_flatMap (partsUpTo_primrec.to_comp.comp hB)
    (computable_list_map (primCands_computable.comp Computable.fst)
      (shapeCert_computable.comp (Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))).to₂).to₂

/-- **The sorted even branch is covered by the listed certificates** (Theorem 45.2): when at every code of the
branch denoting a sheet of finite raw type, some parts of code at most `B c` and a candidate of Theorem 11.1 pass the
full check and the even checks at the cyclic datum of the candidate, with a true augmented sentence, the list of
the parts of code at most `B c` at all candidates covers the branch. -/
theorem sortedEvenCovered_of_bound (B : SheetCode → ℕ) (hB : Computable B)
    (h : ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = Compile.Bal.Branch.sortedEven →
      Denotes c S → S.IsSheet → S.FRT → Described c S L →
        ∃ (D : EvenParts) (w : PrimCert) (d : CycCode), encode D ≤ B c ∧ w ∈ primCands c ∧
          primaryCertFull c w = true ∧ cycOf c w = some d ∧
          evenValid moreQ c (some d) (D.shape moreQ c (some d)) = true ∧
          ((evenAug (D.shape moreQ c (some d)) (layOf (D.shape moreQ c (some d)))).compileV []).Holds (envOf L)) :
    ∃ xs : SheetCode → List (evenSpecQ 0).cert.denote, Computable xs ∧
      ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = Compile.Bal.Branch.sortedEven →
        Denotes c S → S.IsSheet → S.FRT → Described c S L →
          ∃ x ∈ xs c, (evenSpecQ 0).valid c ((evenSpecQ 0).fill x) = true ∧
            ((evenSpecQ 0).sent c ((evenSpecQ 0).fill x)).Holds (envOf L) := by
  refine ⟨evenList B, evenList_computable hB, fun c S L hb hd hs hf hl => ?_⟩
  obtain ⟨D, w, d, hD, hw, hp, hcyc, hv, hh⟩ := h c S L hb hd hs hf hl
  refine ⟨shapeCert c D w, List.mem_flatMap.2 ⟨D, mem_partsUpTo hD, List.mem_map.2 ⟨w, hw, rfl⟩⟩, ?_, ?_⟩
  · show (primaryCertFull c w && evenValid moreQ c (cycOf c w) (D.shape moreQ c (cycOf c w))) = true
    rw [hp, hcyc, hv]
    rfl
  · show ((evenAug (D.shape moreQ c (cycOf c w)) (layOf (D.shape moreQ c (cycOf c w)))).compileV []).Holds (envOf L)
    rw [hcyc]
    exact hh

end SymPlGH.Decision.Even.Exist
