module

public import SymPlGH.Even.Direct.Seed.SeedEntrance

/-!
# The tail of a vertex gadget

Lemma 14.3 (vertex gadget) after Lemma 14.21: at a vertex `v` of the shore `s` with black darts `i_0, …, i_(m-1)` in
rotation order, the carry leaves the vertex state on the string of grade `m`; at the white angle
after `i_k` a junction drops one letter `W` towards the edge of `E_-` of that angle and passes the
rest, of grade one less, to the strip on the stem of `i_(k+1)` (the reorder of Lemma 14.13 replaced by
the whole own passage, Lemma 14.20); the last angle drops the last letter.

The ribbons of a gadget are named `nm t d` by a tag `t` and a dart `d`: the piece of string at
the angle after `d` (`t = 0`), the dropped letter (`1`), the string reaching the stem of `d`
(`2`), the root of the stem of `d` (`3`) and the leg of the corner of `d` (`4`).

`tail_value`: with every root of the stems set to the colour `x` of the vertex and the string
entering with the class vector `v_(C(x))`, the contraction of the tail is
`∏_k [leg of i_k = x] · ∏_k v_(C(x))^(-1)(drop k)`: each junction splits the class vector
(`jnValue`), each strip keeps the colour by the matched identity (`matched`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- Two summands, the second not reading the first ribbon: the first ribbon is summed first. -/
theorem sumCol_cons_contract {K : Type} [CommRing K] (dim : ℕ → ℕ) (word : ℕ → Word) (p : ℕ) (J : List ℕ)
    (distinct : (p :: J).Nodup) (f g : (ℕ → List ℕ) → K) (hg : Indep g [p]) (c : ℕ → List ℕ) :
    sumCol dim word (p :: J) (fun c' => f c' * g c') c =
      sumCol dim word J (fun c' => sumCol dim word [p] f c' * g c') c := by
  have perm : (p :: J).Perm (J ++ [p]) := (List.perm_append_singleton p J).symm
  rw [sumCol_perm dim word perm distinct,sumCol_append]
  congr 1
  funext c'
  rw [show (fun c'' => f c'' * g c'') = (fun c'' => g c'' * f c'') from funext fun _ => mul_comm _ _,
    sumCol_mul_left dim word [p] g f (fun c'' e l he => hg c'' e l he) c',mul_comm]

/-- The ribbons at the ports of a list of nodes. -/
def nodePorts (vs : List MacroVertex) : List ℕ := vs.flatMap fun v => v.2.map Prod.fst

/-- A product of node tensors does not read the ribbons outside their ports. -/
theorem indep_nodes {K : Type} [CommRing K] (A : Alphabet K) (ws : WordProgram) (word : ℕ → Word)
    (vs : List MacroVertex) (S : List ℕ) (away : ∀ e ∈ S, e ∉ nodePorts vs) :
    Indep (fun c => (vs.map (vertexTensor A ws word c)).prod) S := by
  intro c e l he
  refine prod_update A ws word vs c e l fun v hv hev => away e he ?_
  exact List.mem_flatMap.mpr ⟨v,hv,hev⟩

/-- A junction node (an owner) with ports `[piece, drop, rest]`: the incoming piece is read as stored, the drop
and the rest, which it sends, are read flagged (dual word, reversed indices). -/
def junctionNode (recipe : Expr) (piece drop rest : ℕ) : MacroVertex :=
  (.inr recipe,[(piece,false),(drop,true),(rest,true)])

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field)

/-- The nodes of the tail after the dart `d`, with the darts `ds` still to visit and the string of
grade `g` leaving `d`. -/
def tailNodes (s : Bool) (nm : ℕ → ℕ → ℕ) : ℕ → ℕ → List ℕ → List MacroVertex
  | _, _, [] => []
  | g, d, e :: rest =>
      junctionNode (E.jn s g) (nm 0 d) (nm 1 d) (nm 2 e) ::
        stripNode (T.strip s) (nm 3 e) (nm 2 e) (nm 0 e) (nm 4 e) ::
          tailNodes s nm (predGrade E.N g) e rest

/-- The ribbons summed in the tail after `d`. -/
def tailInternal (nm : ℕ → ℕ → ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | d, e :: rest => nm 0 d :: nm 2 e :: tailInternal nm e rest

/-- The dropped ribbons of the tail after `d` (the last piece is the last drop). -/
def tailDrops (nm : ℕ → ℕ → ℕ) : ℕ → List ℕ → List ℕ
  | d, [] => [nm 0 d]
  | d, e :: rest => nm 1 d :: tailDrops nm e rest

/-- The words of the tail ribbons. -/
def TailWords (s : Bool) (nm : ℕ → ℕ → ℕ) (word : ℕ → Word) : ℕ → ℕ → List ℕ → Prop
  | g, d, [] => word (nm 0 d) = E.str s g
  | g, d, e :: rest => word (nm 0 d) = E.str s g ∧ word (nm 1 d) = E.str s 1 ∧
      word (nm 2 e) = E.str s (predGrade E.N g) ∧ word (nm 3 e) = [(T.L.strand s,false)] ∧
      word (nm 4 e) = [(T.L.strand s,false)] ∧ TailWords s nm word (predGrade E.N g) e rest

/-- The names are injective in the tag (below `9`) and the dart. -/
def NamesInj (nm : ℕ → ℕ → ℕ) : Prop := ∀ t d t' d', t < 9 → t' < 9 → nm t d = nm t' d' → t = t' ∧ d = d'

/-- The grade of `1` is `1`. -/
theorem gradeOf_one (N : ℕ) : gradeOf N 1 = 1 := by simp [gradeOf]

/-- The predecessor grade of the grade of `r ≥ 2` is the grade of `r - 1`. -/
theorem predGrade_gradeOf (N r : ℕ) (pos : 0 < N) (hr : 2 ≤ r) : predGrade N (gradeOf N r) = gradeOf N (r - 1) := by
  obtain ⟨a,rfl⟩ : ∃ a, r = a + 2 := ⟨r - 2,by omega⟩
  show predGrade N ((a + 2 - 1) % N + 1) = (a + 2 - 1 - 1) % N + 1
  have e1 : a + 2 - 1 = a + 1 := by omega
  rw [e1,Nat.add_sub_cancel]
  unfold predGrade
  rcases Nat.lt_or_ge 1 N with h1 | h1
  · rw [Nat.add_mod_eq_ite,Nat.mod_eq_of_lt h1]
    have := Nat.mod_lt a pos
    split_ifs <;> omega
  · have : N = 1 := by omega
    subst this
    simp [Nat.mod_one]

/-- Every grade is positive. -/
theorem gradeOf_pos (N r : ℕ) : 1 ≤ gradeOf N r := by simp [gradeOf]

/-- Every grade is at most `N`. -/
theorem gradeOf_le (N r : ℕ) (pos : 0 < N) : gradeOf N r ≤ N := by
  have := Nat.mod_lt (r - 1) pos
  simp only [gradeOf]
  omega

section TailValue

variable (ws : WordProgram) (word : ℕ → Word) (s : Bool) (nm : ℕ → ℕ → ℕ)

/-- The ports of the tail after `d` are the piece and the drop of `d` and ribbons of the later
darts. -/
theorem mem_tailPorts : ∀ (g d : ℕ) (ds : List ℕ) (r : ℕ), r ∈ nodePorts (tailNodes T E s nm g d ds) →
    r = nm 0 d ∨ r = nm 1 d ∨ ∃ t < 5, ∃ e ∈ ds, r = nm t e
  | _, _, [], r, h => by simp [tailNodes,nodePorts] at h
  | g, d, e :: rest, r, h => by
      simp only [tailNodes,nodePorts,List.flatMap_cons,junctionNode,stripNode,List.map_cons,List.map_nil,
        List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with (h | h | h) | (h | h | h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨2,by omega,e,List.mem_cons_self,h⟩)
      · exact Or.inr (Or.inr ⟨3,by omega,e,List.mem_cons_self,h⟩)
      · exact Or.inr (Or.inr ⟨2,by omega,e,List.mem_cons_self,h⟩)
      · exact Or.inr (Or.inr ⟨4,by omega,e,List.mem_cons_self,h⟩)
      · exact Or.inr (Or.inr ⟨0,by omega,e,List.mem_cons_self,h⟩)
      · rcases mem_tailPorts (predGrade E.N g) e rest r h with h | h | ⟨t,ht,e',he',h⟩
        · exact Or.inr (Or.inr ⟨0,by omega,e,List.mem_cons_self,h⟩)
        · exact Or.inr (Or.inr ⟨1,by omega,e,List.mem_cons_self,h⟩)
        · exact Or.inr (Or.inr ⟨t,ht,e',List.mem_cons_of_mem e he',h⟩)

/-- The summed ribbons of the tail after `d` are pieces (tag `0`) of `d` and the later darts and
strings (tag `2`) of the later darts. -/
theorem mem_tailInternal : ∀ (d : ℕ) (ds : List ℕ) (r : ℕ), r ∈ tailInternal nm d ds →
    (r = nm 0 d ∧ ds ≠ []) ∨ ∃ e ∈ ds, (r = nm 2 e ∨ (r = nm 0 e ∧ e ∈ ds.dropLast))
  | _, [], r, h => by simp [tailInternal] at h
  | d, e :: rest, r, h => by
      simp only [tailInternal,List.mem_cons] at h
      rcases h with h | h | h
      · exact Or.inl ⟨h,List.cons_ne_nil e rest⟩
      · exact Or.inr ⟨e,List.mem_cons_self,Or.inl h⟩
      · rcases mem_tailInternal e rest r h with ⟨h,ne⟩ | ⟨e',he',h⟩
        · refine Or.inr ⟨e,List.mem_cons_self,Or.inr ⟨h,?_⟩⟩
          obtain ⟨a,as,rfl⟩ := List.exists_cons_of_ne_nil ne
          simp
        · refine Or.inr ⟨e',List.mem_cons_of_mem e he',?_⟩
          rcases h with h | ⟨h,hl⟩
          · exact Or.inl h
          · refine Or.inr ⟨h,?_⟩
            cases rest with
            | nil => simp at he'
            | cons a as => exact List.mem_cons_of_mem e hl

/-- The internal ribbons of a tail with distinct darts are distinct. -/
theorem tailInternal_nodup (inj : NamesInj nm) : ∀ (d : ℕ) (ds : List ℕ), (d :: ds).Nodup →
    (tailInternal nm d ds).Nodup
  | _, [], _ => by simp [tailInternal]
  | d, e :: rest, nd => by
      simp only [tailInternal]
      have ndRest : (e :: rest).Nodup := (List.nodup_cons.mp nd).2
      have dOut : d ∉ e :: rest := (List.nodup_cons.mp nd).1
      have eOut : e ∉ rest := (List.nodup_cons.mp ndRest).1
      refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,tailInternal_nodup inj e rest ndRest⟩⟩
      · simp only [List.mem_cons]
        rintro (h | h)
        · exact absurd (inj 0 d 2 e (by omega) (by omega) h).1 (by omega)
        · rcases mem_tailInternal nm e rest _ h with ⟨h,_⟩ | ⟨e',he',h | ⟨h,_⟩⟩
          · exact dOut ((inj 0 d 0 e (by omega) (by omega) h).2 ▸ List.mem_cons_self)
          · exact absurd (inj 0 d 2 e' (by omega) (by omega) h).1 (by omega)
          · exact dOut ((inj 0 d 0 e' (by omega) (by omega) h).2 ▸ List.mem_cons_of_mem e he')
      · intro h
        rcases mem_tailInternal nm e rest _ h with ⟨h,_⟩ | ⟨e',he',h | ⟨h,_⟩⟩
        · exact absurd (inj 2 e 0 e (by omega) (by omega) h).1 (by omega)
        · exact eOut ((inj 2 e 2 e' (by omega) (by omega) h).2 ▸ he')
        · exact absurd (inj 2 e 0 e' (by omega) (by omega) h).1 (by omega)

end TailValue

end SymPlGH.Record.Direct
