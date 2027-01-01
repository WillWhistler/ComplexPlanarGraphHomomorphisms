module

public import SymPlGH.Even.Direct.Seed.SeedMacro
public import SymPlGH.Even.Direct.Seed.SeedTail
public import SymPlGH.Even.Direct.Seed.SeedProgramValue

/-!
# The seed gadgets in closed form

Lemmas 14.3 and 14.23: the tail of a
vertex gadget visits the black darts `d_0, …, d_k` of the vertex with the strings of grades
`gradeOf N (k + 1 - i)` (`tailTriples_closed`), and the words of the seed ribbons are entries of
the seed word list at fixed codes (`wordOf`). These closed forms are the shape in which the seed
program writes the gadgets.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ### Grades -/

/-! ### The tail visits -/

/-- The visits of the tail: the grade of the string leaving a dart, the dart, and the next dart. -/
def tailTriples (N : ℕ) : ℕ → ℕ → List ℕ → List (ℕ × ℕ × ℕ)
  | _, _, [] => []
  | g, d, e :: rest => (g,d,e) :: tailTriples N (predGrade N g) e rest

/-- **The visits of the tail in closed form.** -/
theorem tailTriples_closed (N : ℕ) (hN : 0 < N) : ∀ (d : ℕ) (rest : List ℕ),
    tailTriples N (gradeOf N (rest.length + 1)) d rest =
      rest.mapIdx fun i e => (gradeOf N (rest.length + 1 - i),(d :: rest)[i]?.getD 0,e)
  | d, [] => rfl
  | d, e :: rest => by
      rw [tailTriples,List.mapIdx_cons,List.length_cons,predGrade_gradeOf N _ hN (by omega),Nat.add_sub_cancel,
        tailTriples_closed N hN e rest]
      simp only [Nat.sub_zero,List.getElem?_cons_zero,Option.getD_some,List.cons.injEq,true_and]
      refine List.mapIdx_eq_mapIdx_iff.mpr fun i h => ?_
      simp only [List.getElem?_cons_succ]
      congr 2
      omega

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ)

/-- The two nodes of one visit of the tail. -/
def tailVisitNodes (s : Bool) (t : ℕ × ℕ × ℕ) : List MacroVertex :=
  [junctionNode (E.jn s t.1) (nm 0 t.2.1) (nm 1 t.2.1) (nm 2 t.2.2),
    stripNode (T.strip s) (nm 3 t.2.2) (nm 2 t.2.2) (nm 0 t.2.2) (nm 4 t.2.2)]

/-- The tail nodes are the visit nodes of the tail triples. -/
theorem tailNodes_eq (s : Bool) : ∀ (g d : ℕ) (rest : List ℕ),
    tailNodes T E s nm g d rest = (tailTriples E.N g d rest).flatMap (tailVisitNodes T E nm s)
  | _, _, [] => rfl
  | g, d, e :: rest => by
      rw [tailNodes,tailTriples,List.flatMap_cons,tailNodes_eq s _ e rest]
      rfl

/-! ### Word codes -/

/-- The code of the strand word of a shore. -/
def strandCode (s : Bool) : ℕ := if s then 1 else 0

/-- The code of the host word. -/
def hostCode : ℕ := 2

/-- The code of the string of grade `j`. -/
def strCode (s : Bool) (j : ℕ) : ℕ := 3 + (if s then E.N else 0) + (j - 1)

/-- The code of the decoder input word of the state `n`. -/
def zCode (s : Bool) (n : ℕ) : ℕ := 3 + 2 * E.N + (if s then E.fieldCount false else 0) + n

/-- The word of a code. -/
def wordOf (c : ℕ) : Word := (seedWordList T E).getD c []

/-- The seed word list, written out. -/
theorem seedWordList_eq : seedWordList T E =
    [[(T.L.strand false,false)],[(T.L.strand true,false)],[(T.L.host,false)]] ++
      (((List.range E.N).map fun j => E.str false (j + 1)) ++ ((List.range E.N).map fun j => E.str true (j + 1))) ++
      (((List.range (E.fieldCount false)).map fun n => E.zword false n) ++
        ((List.range (E.fieldCount true)).map fun n => E.zword true n)) := by
  simp [seedWordList]

/-- The word of a strand code is the strand letter. -/
theorem wordOf_strand (s : Bool) : wordOf T E (strandCode s) = [(T.L.strand s,false)] := by
  cases s <;> simp [wordOf,strandCode,seedWordList_eq]

/-- The word of the host code is the host letter. -/
theorem wordOf_host : wordOf T E hostCode = [(T.L.host,false)] := by
  simp [wordOf,hostCode,seedWordList_eq]

/-- The word of a strand code of a grade in range is the strand word of that grade. -/
theorem wordOf_str (s : Bool) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ E.N) : wordOf T E (strCode T E s j) = E.str s j := by
  unfold wordOf strCode
  rw [seedWordList_eq,List.getD_eq_getElem?_getD]
  cases s
  · simp only [Bool.false_eq_true,ite_false,add_zero]
    rw [List.append_assoc,List.getElem?_append_right (by simp),List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp; omega)]
    simp only [List.length_cons,List.length_nil,List.getElem?_map,List.getElem?_range (by omega : 3 + (j - 1) - (0 + 1 + 1 + 1) < E.N)]
    simp only [Option.map_some,Option.getD_some]
    congr 1
    omega
  · simp only [ite_true]
    rw [List.append_assoc,List.getElem?_append_right (by simp; omega),List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons,List.length_nil,List.length_map,List.length_range,List.getElem?_map,
      List.getElem?_range (by omega : 3 + E.N + (j - 1) - (0 + 1 + 1 + 1) - E.N < E.N)]
    simp only [Option.map_some,Option.getD_some]
    congr 1
    omega

/-- The word of a field code is the field word. -/
theorem wordOf_z (s : Bool) (n : ℕ) (hn : n < E.fieldCount s) : wordOf T E (zCode T E s n) = E.zword s n := by
  unfold wordOf zCode
  rw [seedWordList_eq,List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp; omega)]
  cases s
  · simp only [Bool.false_eq_true,ite_false,add_zero]
    rw [List.getElem?_append_left (by simp; omega)]
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range,
      List.getElem?_map,List.getElem?_range (by omega : 3 + 2 * E.N + n - (0 + 1 + 1 + 1 + (E.N + E.N)) < E.fieldCount false)]
    simp only [Option.map_some,Option.getD_some]
    congr 1
    omega
  · simp only [ite_true]
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range,
      List.getElem?_map,List.getElem?_range (by omega : 3 + 2 * E.N + E.fieldCount false + n - (0 + 1 + 1 + 1 + (E.N + E.N)) -
        E.fieldCount false < E.fieldCount true)]
    simp only [Option.map_some,Option.getD_some]
    congr 1
    omega

/-! ### The ribbons of a gadget by codes -/

/-- The ribbons of one visit of the tail, by codes. -/
def tailVisitCodes (s : Bool) (t : ℕ × ℕ × ℕ) : List (ℕ × ℕ) :=
  [(nm 0 t.2.1,strCode T E s t.1),(nm 1 t.2.1,strCode T E s 1),(nm 2 t.2.2,strCode T E s (predGrade E.N t.1))]

/-- The ribbons of the gadget of a vertex, by codes. -/
def gadgetCodes (s : Bool) (n f : ℕ) (rest : List ℕ) : List (ℕ × ℕ) :=
  (f :: rest).map (fun d => (nm 4 d,strandCode s)) ++ (f :: rest).map (fun d => (nm 8 d,hostCode)) ++
    [(nm 7 f,hostCode),(nm 5 f,strandCode s),(nm 6 f,zCode T E s n)] ++ rest.map (fun d => (nm 3 d,strandCode s)) ++
    ((tailTriples E.N (gradeOf E.N (rest.length + 1)) f rest).flatMap (tailVisitCodes T E nm s) ++
      [(nm 0 ((f :: rest).getLast (List.cons_ne_nil _ _)),strCode T E s 1)])

/-- The tail ribbons of a vertex by codes. -/
theorem tailRibbons_codes (s : Bool) : ∀ (g d : ℕ) (rest : List ℕ), 1 ≤ g → g ≤ E.N →
    tailRibbons T E nm s g d rest =
      ((tailTriples E.N g d rest).flatMap (tailVisitCodes T E nm s) ++
        [(nm 0 ((d :: rest).getLast (List.cons_ne_nil _ _)),strCode T E s (Nat.iterate (predGrade E.N) rest.length g))]).map
        fun p => (p.1,wordOf T E p.2)
  | g, d, [], h1, h2 => by
      simp [tailRibbons,tailTriples,wordOf_str T E s g h1 h2]
  | g, d, e :: rest, h1, h2 => by
      have p1 := predGrade_pos E.N g E.N_pos h1
      have p2 := predGrade_le E.N g h2
      rw [tailRibbons,tailRibbons_codes s _ e rest p1 p2]
      simp only [tailTriples,List.flatMap_cons,tailVisitCodes,List.cons_append,List.map_cons,
        List.getLast_cons_cons,List.length_cons,Function.iterate_succ,Function.comp_apply]
      rw [wordOf_str T E s g h1 h2,wordOf_str T E s 1 le_rfl E.N_pos,wordOf_str T E s _ p1 p2]
      rfl

/-- Iterating the predecessor grade from the grade of `k + 1` reaches grade one after `k` steps. -/
theorem iterate_predGrade_gradeOf (N : ℕ) (hN : 0 < N) : ∀ k, Nat.iterate (predGrade N) k (gradeOf N (k + 1)) = 1
  | 0 => gradeOf_one N
  | k + 1 => by
      rw [Function.iterate_succ,Function.comp_apply,predGrade_gradeOf N _ hN (by omega),Nat.add_sub_cancel]
      exact iterate_predGrade_gradeOf N hN k

/-- **The ribbons of a gadget are the entries of its codes.** -/
theorem gadgetRibbons_codes (v : SeedVertex) (hn : v.state < E.fieldCount v.shore) :
    gadgetRibbons T E nm v = (gadgetCodes T E nm v.shore v.state v.first v.rest).map fun p => (p.1,wordOf T E p.2) := by
  have tail := tailRibbons_codes T E nm v.shore (gradeOf E.N (v.rest.length + 1)) v.first v.rest
    (gradeOf_pos _ _) (gradeOf_le _ _ E.N_pos)
  rw [iterate_predGrade_gradeOf E.N E.N_pos] at tail
  simp only [gadgetRibbons,gadgetCodes,SeedVertex.darts,List.map_append,List.map_cons,List.map_map,
    Function.comp_def,List.map_nil,tail,wordOf_strand,wordOf_host,wordOf_z T E _ _ hn]

end SymPlGH.Record.Direct
