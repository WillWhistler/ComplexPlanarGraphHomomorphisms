module

public import SymPlGH.Decision.Compile.Bal.Graded.DecCheck
public import SymPlGH.Decision.Compile.Bal.Graded.RequestCode

/-!
# The memberships added by the completion

Table 41.format ("Added by the completion: the lists of Lemma 43.spanning for (CK1), (CK6) to (CK8) and the
answers") and Section 44.2 ("The certificate"). Every membership that the checks of a grading part ask for is one
request of the completed grading part: the memberships of the grading letters, the blocks of the presentations,
the rules and the overlaps (`reqMems`), those of the answers (`ansMems`), and, with components, those of the
answer tests of the decoding at the layout of the shape (`ansTestsAll`). The list `reqList` is computed from the
shape and the other entries of the grading part, never from its requests (`reqList_withMems`); the completion
`fillReq` lists the requests of all of them (`packRequest_mem_fillReq`), and it is computable
(`fillReq_computable`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal

/-- The grading part with the requests `l`. -/
def GPart.withMems (g : GPart) (l : List MemC) : GPart :=
  (g.fac, g.outer, g.basis, g.lets, g.wraps, g.rules, g.ans, g.brg, l)

@[simp] theorem GPart.mems_withMems (g : GPart) (l : List MemC) : (g.withMems l).mems = l := rfl

/-- **The memberships of a grading part**: those of the checks of the grading part and of the answers and, with
components, those of the answer tests of the decoding at the layout of the shape. -/
def reqList (s : Shape) (g : GPart) : List TM :=
  reqMems s g ++ g.ans.flatMap (ansMems (ltabOf s g) g.lets g.wraps g.fac) ++
    (s.layout Cols.ColsLayout).elim [] fun lay =>
      if g.brg = [] then [] else (ansTestsAll s g lay).flatMap Prod.fst

/-- **The requests of a grading part.** -/
def reqTable (s : Shape) (g : GPart) : List MemC := (reqList s g).map packRequest

/-- **The completion of a grading part by its requests.** -/
def fillReq (s : Shape) (g : GPart) : GPart := g.withMems (reqTable s g)

theorem reqMems_withMems (s : Shape) (g : GPart) (l : List MemC) : reqMems s (g.withMems l) = reqMems s g := rfl

theorem ansTestsAll_withMems (s : Shape) (g : GPart) (l : List MemC) (lay : Cols.ColsLayout) :
    ansTestsAll s (g.withMems l) lay = ansTestsAll s g lay := rfl

theorem reqList_withMems (s : Shape) (g : GPart) (l : List MemC) : reqList s (g.withMems l) = reqList s g := rfl

theorem fillReq_fillReq (s : Shape) (g : GPart) : fillReq s (fillReq s g) = fillReq s g := rfl

/-- **The completion requests every membership** of the checks of its grading part. -/
theorem packRequest_mem_fillReq {s : Shape} {g : GPart} {m : TM} (hm : m ∈ reqList s (fillReq s g)) :
    packRequest m ∈ (fillReq s g).mems :=
  List.mem_map_of_mem hm

theorem mem_reqList_reqMems {s : Shape} {g : GPart} {m : TM} (hm : m ∈ reqMems s g) : m ∈ reqList s g :=
  List.mem_append_left _ (List.mem_append_left _ hm)

theorem mem_reqList_ansMems {s : Shape} {g : GPart} {a : AnsC} (ha : a ∈ g.ans) {m : TM}
    (hm : m ∈ ansMems (ltabOf s g) g.lets g.wraps g.fac a) : m ∈ reqList s g :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, hm⟩))

theorem mem_reqList_ansTests {s : Shape} {g : GPart} {lay : Cols.ColsLayout}
    (hl : s.layout Cols.ColsLayout = some lay) (hb : g.brg ≠ [])
    {t : List TM × List (List MTok × List MTok)} (ht : t ∈ ansTestsAll s g lay) {m : TM} (hm : m ∈ t.1) :
    m ∈ reqList s g := by
  refine List.mem_append_right _ ?_
  rw [hl]
  simp only [Option.elim, hb, ite_false]
  exact List.mem_flatMap.2 ⟨t, ht, hm⟩

/-! ### Computability -/

section Comp

open Primrec

theorem withMems_primrec : Primrec₂ GPart.withMems := by
  have g : Primrec fun x : GPart × List MemC => x.1 := fst
  exact (Primrec.pair (GPart.fac_primrec.comp g) (Primrec.pair (GPart.outer_primrec.comp g)
    (Primrec.pair (GPart.basis_primrec.comp g) (Primrec.pair (GPart.lets_primrec.comp g)
    (Primrec.pair (GPart.wraps_primrec.comp g) (Primrec.pair (GPart.rules_primrec.comp g)
    (Primrec.pair (GPart.ans_primrec.comp g) (Primrec.pair (GPart.brg_primrec.comp g) snd)))))))).to₂

theorem reqList_computable : Computable₂ reqList := by
  have s : Primrec fun x : Shape × GPart => x.1 := fst
  have g : Primrec fun x : Shape × GPart => x.2 := snd
  have h1 : Primrec fun x : Shape × GPart => reqMems x.1 x.2 := pr_reqMems
  have h2 : Primrec fun x : Shape × GPart => x.2.ans.flatMap (ansMems (ltabOf x.1 x.2) x.2.lets x.2.wraps x.2.fac) := by
    have x : Primrec fun y : (Shape × GPart) × AnsC => y.1 := fst
    have hm := pr_ansMems.comp (Primrec.pair (Primrec.pair (pr_ltabOf.comp (s.comp x) (g.comp x))
      (Primrec.pair (GPart.lets_primrec.comp (g.comp x)) (GPart.wraps_primrec.comp (g.comp x))))
      (Primrec.pair (GPart.fac_primrec.comp (g.comp x)) snd))
    exact list_flatMap (GPart.ans_primrec.comp g) hm.to₂
  have h3 : Primrec fun y : (Shape × GPart) × Cols.ColsLayout =>
      if y.1.2.brg = [] then ([] : List TM) else (ansTestsAll y.1.1 y.1.2 y.2).flatMap Prod.fst := by
    have hb : PrimrecPred fun y : (Shape × GPart) × Cols.ColsLayout => y.1.2.brg = [] :=
      Primrec.eq.comp (GPart.brg_primrec.comp (snd.comp fst)) (const [])
    exact ite hb (const []) (list_flatMap ansTestsAll_primrec (fst.comp snd).to₂)
  have hl : Computable fun x : Shape × GPart => x.1.layout Cols.ColsLayout :=
    (Shape.layout_computable Cols.ColsLayout).comp Computable.fst
  have h4 : Computable fun x : Shape × GPart => (x.1.layout Cols.ColsLayout).elim [] fun lay =>
      if x.2.brg = [] then ([] : List TM) else (ansTestsAll x.1 x.2 lay).flatMap Prod.fst := by
    refine (Computable.option_casesOn hl (Computable.const []) h3.to_comp.to₂).of_eq fun x => ?_
    cases x.1.layout Cols.ColsLayout <;> rfl
  exact (Primrec.list_append.to_comp.comp (Primrec.list_append.to_comp.comp h1.to_comp h2.to_comp) h4).to₂

theorem fillReq_computable : Computable₂ fillReq := by
  have h : Computable fun x : Shape × GPart => (reqList x.1 x.2).map packRequest :=
    (Primrec.list_map Primrec.id (packRequest_primrec.comp Primrec.snd).to₂).to_comp.comp reqList_computable
  have hw : Computable fun x : Shape × GPart => x.2.withMems ((reqList x.1 x.2).map packRequest) :=
    (withMems_primrec.to_comp : Computable₂ GPart.withMems).comp Computable.snd h
  exact hw.to₂

end Comp

end SymPlGH.Decision.Compile.Bal.Graded
