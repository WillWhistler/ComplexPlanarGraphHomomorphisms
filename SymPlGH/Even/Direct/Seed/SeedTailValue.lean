module

public import SymPlGH.Even.Direct.Seed.SeedTail

/-!
# The value of the tail of a vertex gadget

Lemma 14.3 with
Lemma 14.21: the junctions split the class vector of the
vertex colour (`EntranceCoupons.jnValue`) and the strips on the stems keep the colour by the
matched identity (`EntranceCoupons.matched`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field)
  (ws : WordProgram) (word : ℕ → Word) (s : Bool) (nm : ℕ → ℕ → ℕ)

/-- The node product of a list of nodes at an assignment. -/
abbrev nodeProd (vs : List MacroVertex) (c : ℕ → List ℕ) : K' := (vs.map (vertexTensor T.alphabet ws word c)).prod

/-- The tensor of a junction node is the value of its recipe. -/
theorem vertexTensor_junction (c : ℕ → List ℕ) (recipe : Expr) (piece drop rest : ℕ) :
    vertexTensor T.alphabet ws word c (junctionNode recipe piece drop rest) =
      recipe.eval T.alphabet ws (c piece ++ ((c drop).reverse ++ (c rest).reverse)) [] := by
  simp [vertexTensor,junctionNode,portColour]

omit [Field K'] [StarRing K'] in
/-- A factor reading one ribbon `r` does not read the other ribbons. -/
theorem indep_read (F : List ℕ → K') (r : ℕ) (S : List ℕ) (out : r ∉ S) : Indep (fun c => F (c r)) S := by
  intro c e l he
  have : r ≠ e := fun h => out (h ▸ he)
  simp only [Function.update_of_ne this]

/-- The first piece of a tail carries the strand word of its grade. -/
theorem tailWords_piece {g d : ℕ} {ds : List ℕ} (h : TailWords T E s nm word g d ds) : word (nm 0 d) = E.str s g := by
  cases ds with
  | nil => exact h
  | cons _ _ => exact h.1

set_option maxHeartbeats 1000000 in
/-- **The tail of a vertex gadget** (Section 14). With every root of the later
stems at the colour `x` and the string leaving `d` carrying the class vector of `x`, the contraction
over the tail ribbons is the product of `[leg = x]` over the later darts and of the class vector
`v_(C(x))^(-1)` on every dropped letter. -/
theorem tail_value (inj : NamesInj nm) (more : WordProgram) (hws : ws = E.fixedWords ++ more) (x : ℕ) (hx : x < T.q) :
    ∀ (ds : List ℕ) (g d : ℕ) (c : ℕ → List ℕ), (d :: ds).Nodup → g = gradeOf E.N (ds.length + 1) →
      TailWords T E s nm word g d ds →
      (∀ e ∈ ds, c (nm 3 e) = [x]) →
      (∀ e ∈ ds, Valid T.alphabet.dim [(T.L.strand s,false)] (c (nm 4 e))) →
      (∀ r ∈ tailDrops nm d ds, Valid T.alphabet.dim (E.str s 1) (c r)) →
      sumCol T.alphabet.dim word (tailInternal nm d ds)
          (fun c' => E.vec s g x (c' (nm 0 d)) * nodeProd T ws word (tailNodes T E s nm g d ds) c') c =
        (ds.map fun e => if c (nm 4 e) = [x] then (1 : K') else 0).prod *
          ((tailDrops nm d ds).map fun r => E.vec s 1 x (c r)).prod := by
  intro ds
  induction ds with
  | nil =>
      intro g d c _ hg _ _ _ _
      subst hg
      simp [tailInternal,tailNodes,tailDrops,sumCol,nodeProd,gradeOf_one]
  | cons e rest ih =>
      intro g d c nd hg words roots legs drops
      obtain ⟨wPiece,wDrop,wYin,wRoot,wLeg,wRest⟩ := words
      have ndRest : (e :: rest).Nodup := (List.nodup_cons.mp nd).2
      have dOut : d ∉ e :: rest := (List.nodup_cons.mp nd).1
      have eOut : e ∉ rest := (List.nodup_cons.mp ndRest).1
      have gPos : 1 ≤ g := hg ▸ gradeOf_pos _ _
      have gLe : g ≤ E.N := hg ▸ gradeOf_le _ _ E.N_pos
      have hg' : predGrade E.N g = gradeOf E.N (rest.length + 1) := by
        rw [hg,predGrade_gradeOf _ _ E.N_pos (by simp)]
        simp
      -- the ports of the strip and of the later tail avoid the piece of `d`
      have restPorts : ∀ r ∈ nodePorts (tailNodes T E s nm (predGrade E.N g) e rest),
          r = nm 0 e ∨ r = nm 1 e ∨ ∃ t < 5, ∃ e' ∈ rest, r = nm t e' :=
        fun r hr => mem_tailPorts T E s nm _ e rest r hr
      have internalE := tailInternal_nodup nm inj e rest ndRest
      simp only [tailInternal,tailNodes,tailDrops,nodeProd,List.map_cons,List.prod_cons]
      -- step 1: sum the piece of `d` against the junction
      have step1 := sumCol_cons_contract T.alphabet.dim word (nm 0 d) (nm 2 e :: tailInternal nm e rest)
        (tailInternal_nodup nm inj d (e :: rest) nd)
        (fun c' => E.vec s g x (c' (nm 0 d)) *
          vertexTensor T.alphabet ws word c' (junctionNode (E.jn s g) (nm 0 d) (nm 1 d) (nm 2 e)))
        (fun c' => vertexTensor T.alphabet ws word c' (stripNode (T.strip s) (nm 3 e) (nm 2 e) (nm 0 e) (nm 4 e)) *
          nodeProd T ws word (tailNodes T E s nm (predGrade E.N g) e rest) c')
        (by
          refine Indep.mul ?_ ?_
          · intro c' r l hr
            rw [List.mem_singleton.mp hr]
            refine vertexTensor_update T.alphabet ws word c' _ _ l ?_
            simp only [stripNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
            rintro (h | h | h | h)
            · exact dOut ((inj 0 d 3 e (by omega) (by omega) h).2 ▸ List.mem_cons_self)
            · exact dOut ((inj 0 d 2 e (by omega) (by omega) h).2 ▸ List.mem_cons_self)
            · exact dOut ((inj 0 d 4 e (by omega) (by omega) h).2 ▸ List.mem_cons_self)
            · exact dOut ((inj 0 d 0 e (by omega) (by omega) h).2 ▸ List.mem_cons_self)
          · refine indep_nodes T.alphabet ws word _ _ fun r hr hin => ?_
            rw [List.mem_singleton.mp hr] at hin
            rcases restPorts _ hin with h | h | ⟨t,ht,e',he',h⟩
            · exact dOut ((inj 0 d 0 e (by omega) (by omega) h).2 ▸ List.mem_cons_self)
            · exact dOut ((inj 0 d 1 e (by omega) (by omega) h).2 ▸ List.mem_cons_self)
            · exact dOut ((inj 0 d t e' (by omega) (by omega) h).2 ▸ List.mem_cons_of_mem e he')) c
      rw [show (fun c' => E.vec s g x (c' (nm 0 d)) *
          (vertexTensor T.alphabet ws word c' (junctionNode (E.jn s g) (nm 0 d) (nm 1 d) (nm 2 e)) *
            (vertexTensor T.alphabet ws word c' (stripNode (T.strip s) (nm 3 e) (nm 2 e) (nm 0 e) (nm 4 e)) *
              nodeProd T ws word (tailNodes T E s nm (predGrade E.N g) e rest) c'))) =
          (fun c' => (E.vec s g x (c' (nm 0 d)) *
            vertexTensor T.alphabet ws word c' (junctionNode (E.jn s g) (nm 0 d) (nm 1 d) (nm 2 e))) *
            (vertexTensor T.alphabet ws word c' (stripNode (T.strip s) (nm 3 e) (nm 2 e) (nm 0 e) (nm 4 e)) *
              nodeProd T ws word (tailNodes T E s nm (predGrade E.N g) e rest) c')) from
        funext fun _ => by ring]
      unfold nodeProd at step1
      rw [step1]
      have L_nd : (nm 2 e :: tailInternal nm e rest).Nodup :=
        (List.nodup_cons.mp (tailInternal_nodup nm inj d (e :: rest) nd)).2
      -- facts on which ribbons are summed
      have notInternal : ∀ t, t ≠ 0 → t ≠ 2 → t < 9 → ∀ e', nm t e' ∉ nm 2 e :: tailInternal nm e rest := by
        intro t h0 h2 ht e' h
        rcases List.mem_cons.mp h with h | h
        · exact h2 (inj t e' 2 e (by omega) (by omega) h).1
        · rcases mem_tailInternal nm e rest _ h with ⟨h,_⟩ | ⟨e'',_,h | ⟨h,_⟩⟩
          · exact h0 (inj t e' 0 e (by omega) (by omega) h).1
          · exact h2 (inj t e' 2 e'' (by omega) (by omega) h).1
          · exact h0 (inj t e' 0 e'' (by omega) (by omega) h).1
      have dPieceOut : ∀ e', nm 0 d ≠ nm 2 e' := fun e' h => absurd (inj 0 d 2 e' (by omega) (by omega) h).1 (by omega)
      -- step 2: the junction splits the class vector
      have dropValid : Valid T.alphabet.dim (E.str s 1) (c (nm 1 d)) := drops _ List.mem_cons_self
      rw [sumCol_congr T.alphabet.dim word _ L_nd _
        (fun c' => E.vec s 1 x (c' (nm 1 d)) * (E.vec s (predGrade E.N g) x (c' (nm 2 e)) *
          (vertexTensor T.alphabet ws word c' (stripNode (T.strip s) (nm 3 e) (nm 2 e) (nm 0 e) (nm 4 e)) *
            (List.map (vertexTensor T.alphabet ws word c') (tailNodes T E s nm (predGrade E.N g) e rest)).prod))) c
        (fun c' valid outside => by
          have yinValid : Valid T.alphabet.dim (E.str s (predGrade E.N g)) (c' (nm 2 e)) := by
            rw [← wYin]; exact valid _ List.mem_cons_self
          have dropSame : c' (nm 1 d) = c (nm 1 d) := outside _ (notInternal 1 (by omega) (by omega) (by omega) d)
          have inner : sumCol T.alphabet.dim word [nm 0 d] (fun c'' => E.vec s g x (c'' (nm 0 d)) *
              vertexTensor T.alphabet ws word c'' (junctionNode (E.jn s g) (nm 0 d) (nm 1 d) (nm 2 e))) c' =
              E.vec s 1 x (c' (nm 1 d)) * E.vec s (predGrade E.N g) x (c' (nm 2 e)) := by
            simp only [sumCol,vertexTensor_junction,Function.update_self]
            have ne1 : nm 1 d ≠ nm 0 d := fun h => absurd (inj 1 d 0 d (by omega) (by omega) h).1 (by omega)
            have ne2 : nm 2 e ≠ nm 0 d := fun h => dPieceOut e h.symm
            simp only [Function.update_of_ne ne1,Function.update_of_ne ne2,wPiece,hws,
              Expr.eval_append T.alphabet E.fixedWords more _ (E.jnWithin s g)]
            rw [← E.jnValue s g gPos gLe x hx _ _ (dropSame ▸ dropValid) yinValid]
            exact sumOver_congr _ _ fun _ _ => mul_comm _ _
          rw [inner]
          ring)]
      -- step 3: the dropped letter of `d` leaves the sum
      rw [sumCol_mul_left T.alphabet.dim word _ (fun c' => E.vec s 1 x (c' (nm 1 d))) _
        (indep_read _ (nm 1 d) _ (notInternal 1 (by omega) (by omega) (by omega) d)) c]
      -- step 4: sum the string reaching the stem of `e` against the strip
      have yinOut : ∀ r ∈ nodePorts (tailNodes T E s nm (predGrade E.N g) e rest), r ≠ nm 2 e := by
        intro r hr h
        rcases restPorts r hr with h' | h' | ⟨t,ht,e',he',h'⟩
        · exact absurd (inj 2 e 0 e (by omega) (by omega) (h ▸ h')).1 (by omega)
        · exact absurd (inj 2 e 1 e (by omega) (by omega) (h ▸ h')).1 (by omega)
        · exact eOut ((inj 2 e t e' (by omega) (by omega) (h ▸ h')).2 ▸ he')
      rw [show (fun c' => E.vec s (predGrade E.N g) x (c' (nm 2 e)) *
          (vertexTensor T.alphabet ws word c' (stripNode (T.strip s) (nm 3 e) (nm 2 e) (nm 0 e) (nm 4 e)) *
            (List.map (vertexTensor T.alphabet ws word c') (tailNodes T E s nm (predGrade E.N g) e rest)).prod)) =
          (fun c' => (E.vec s (predGrade E.N g) x (c' (nm 2 e)) *
            vertexTensor T.alphabet ws word c' (stripNode (T.strip s) (nm 3 e) (nm 2 e) (nm 0 e) (nm 4 e))) *
            (List.map (vertexTensor T.alphabet ws word c') (tailNodes T E s nm (predGrade E.N g) e rest)).prod) from
        funext fun _ => by ring]
      rw [sumCol_cons_contract T.alphabet.dim word (nm 2 e) (tailInternal nm e rest) L_nd _ _
        (indep_nodes T.alphabet ws word _ _ fun r hr hin => yinOut r hin (List.mem_singleton.mp hr)) c]
      -- step 5: the matched identity on the strip
      have legValid := legs e List.mem_cons_self
      obtain ⟨j,hj,jq⟩ := valid_single T.alphabet.dim legValid
      rw [T.dim_strand] at jq
      have pg1 : rest = [] → predGrade E.N g = 1 := fun h => by rw [hg',h]; exact gradeOf_one _
      rw [sumCol_congr T.alphabet.dim word _ internalE _
        (fun c' => (if c (nm 4 e) = [x] then (1 : K') else 0) * (E.vec s (predGrade E.N g) x (c' (nm 0 e)) *
          (List.map (vertexTensor T.alphabet ws word c') (tailNodes T E s nm (predGrade E.N g) e rest)).prod)) c
        (fun c' valid outside => by
          have legSame : c' (nm 4 e) = c (nm 4 e) := by
            refine outside _ fun h => ?_
            rcases mem_tailInternal nm e rest _ h with ⟨h,_⟩ | ⟨e'',_,h | ⟨h,_⟩⟩
            · exact absurd (inj 4 e 0 e (by omega) (by omega) h).1 (by omega)
            · exact absurd (inj 4 e 2 e'' (by omega) (by omega) h).1 (by omega)
            · exact absurd (inj 4 e 0 e'' (by omega) (by omega) h).1 (by omega)
          have rootSame : c' (nm 3 e) = c (nm 3 e) := by
            refine outside _ fun h => ?_
            rcases mem_tailInternal nm e rest _ h with ⟨h,_⟩ | ⟨e'',_,h | ⟨h,_⟩⟩
            · exact absurd (inj 3 e 0 e (by omega) (by omega) h).1 (by omega)
            · exact absurd (inj 3 e 2 e'' (by omega) (by omega) h).1 (by omega)
            · exact absurd (inj 3 e 0 e'' (by omega) (by omega) h).1 (by omega)
          have pieceValid : Valid T.alphabet.dim (E.str s (predGrade E.N g)) (c' (nm 0 e)) := by
            by_cases hr : rest = []
            · subst hr
              have same : c' (nm 0 e) = c (nm 0 e) := by
                refine outside _ fun h => ?_
                simp [tailInternal] at h
              rw [same,pg1 rfl]
              exact drops _ (by simp [tailDrops])
            · obtain ⟨a,as,rfl⟩ := List.exists_cons_of_ne_nil hr
              have := valid (nm 0 e) (by simp [tailInternal])
              rwa [wRest.1] at this
          have pieceLen := valid_length pieceValid
          simp only [sumCol]
          rw [sumOver_congr T.alphabet.dim _ (g := fun l => E.vec s (predGrade E.N g) x l *
              wordBlock T.q (T.pass s) (E.str s (predGrade E.N g)) j x l (c' (nm 0 e))) fun l lValid => by
            have ne0 : nm 0 e ≠ nm 2 e := fun h => absurd (inj 0 e 2 e (by omega) (by omega) h).1 (by omega)
            have ne3 : nm 3 e ≠ nm 2 e := fun h => absurd (inj 3 e 2 e (by omega) (by omega) h).1 (by omega)
            have ne4 : nm 4 e ≠ nm 2 e := fun h => absurd (inj 4 e 2 e (by omega) (by omega) h).1 (by omega)
            simp only [Function.update_self]
            congr 1
            refine T.vertexTensor_strip ws word _ s _ _ _ _ (E.str s (predGrade E.N g)) x j l (c' (nm 0 e))
              wRoot wLeg wYin ?_ ?_ ?_ (Function.update_self _ _ _) ?_ (by rw [valid_length lValid,wYin]) pieceLen
            · exact tailWords_piece T E word s nm wRest
            · rw [Function.update_of_ne ne3,rootSame]
              exact roots e List.mem_cons_self
            · rw [Function.update_of_ne ne4,legSame,hj]
            · rw [Function.update_of_ne ne0]]
          rw [wYin,E.matched s _ (by rw [hg']; exact gradeOf_pos _ _) (by rw [hg']; exact gradeOf_le _ _ E.N_pos) x j hx jq _ pieceValid]
          rw [hj]
          by_cases jx : j = x
          · subst jx; simp
          · have : ([j] : List ℕ) ≠ [x] := fun h => jx (List.singleton_inj.mp h)
            simp [jx,this])]
      rw [sumCol_const_mul]
      rw [ih (predGrade E.N g) e c ndRest hg' wRest (fun e' he' => roots e' (List.mem_cons_of_mem e he'))
        (fun e' he' => legs e' (List.mem_cons_of_mem e he'))
        (fun r hr => drops r (List.mem_cons_of_mem _ hr))]
      ring

end SymPlGH.Record.Direct
