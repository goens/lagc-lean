import LAGC.Basic

namespace LAGC


def BooleanExpr.isTrue (e : BooleanExpr) : Prop := e.val = Expr.val (t:=.bool) true
def BooleanExpr.isFalse (e : BooleanExpr) : Prop := e.val = Expr.val (t:=.bool) false

def BooleanExpr.FullyEvaluated (e : BooleanExpr) : Prop := e.isTrue ∨ e.isFalse

abbrev PathCondition := List BooleanExpr

structure EventMarker where
  label : String
  args : List Expr
deriving DecidableEq

namespace PathCondition
def FullyEvaluated (pc : PathCondition) : Prop :=
  ∀ e ∈ pc, e.FullyEvaluated

def Consistent (pc : PathCondition) : Prop :=
  ∀ e ∈ pc, e.FullyEvaluated ∧ e.isTrue

@[simp, grind →] theorem consistent_fullyEvaluated (pc : PathCondition) :
  pc.Consistent → pc.FullyEvaluated := fun h e he => (h e he).left

def vars (pc : PathCondition) : List Var :=
  pc.foldl (fun acc e => acc ++ e.val.vars) []

def WellTypedFunction (f : Expr → Expr) : Prop :=
  ∀ (e) {t}, e.WellTyped t → (f e).WellTyped t

def PathCondition.map {f : Expr → Expr} (hWT : WellTypedFunction f)
  (pc : PathCondition) : PathCondition :=
  pc.map (fun e => { val := f e.val, property := hWT e.val e.property })

end PathCondition

inductive SymbolicTraceStep
  | ev : EventMarker → SymbolicTraceStep
  | st : SymbolicState → SymbolicTraceStep

namespace SymbolicTraceStep

instance : Coe EventMarker SymbolicTraceStep where
  coe := SymbolicTraceStep.ev

instance : Coe SymbolicState SymbolicTraceStep where
  coe := SymbolicTraceStep.st

 instance : HasSubset SymbolicTraceStep where
   Subset
   | .ev e₁, .ev e₂ => e₁ = e₂
   | .st σ₁, .st σ₂ => σ₁ ⊆ σ₂
   | _, _ => False

def subsetBool : SymbolicTraceStep → SymbolicTraceStep → Bool
  | .ev e₁, .ev e₂ => if e₁ = e₂ then true else false
  | .st σ₁, .st σ₂ => if σ₁.IsExtension σ₂ then true else false
  | _, _ => false

theorem subsetBool_correct (s₁ s₂ : SymbolicTraceStep) : subsetBool s₁ s₂ = true ↔ s₁ ⊆ s₂ := by
  cases s₁ <;> cases s₂ <;> simp [subsetBool, Subset]

instance : DecidableRel SymbolicTraceStep.instHasSubset.Subset := fun s₁ s₂ =>
   decidable_of_iff (subsetBool s₁ s₂ = true) (subsetBool_correct s₁ s₂)

end SymbolicTraceStep

abbrev SymbolicTrace := List SymbolicTraceStep

namespace SymbolicTrace
@[match_pattern]
def step : SymbolicTrace → SymbolicTraceStep → SymbolicTrace
  | trace, step => trace ++ [step]

infixl:50 " ↷ " => SymbolicTrace.step

def first? (τ : SymbolicTrace) : Option SymbolicTraceStep := τ.head?
def last? (τ : SymbolicTrace) : Option SymbolicTraceStep := τ.reverse.head?
def first (τ : SymbolicTrace) (hnempty : τ ≠ []) : SymbolicTraceStep := τ[0]'(by grind)
def last (τ : SymbolicTrace) (hnempty : τ ≠ []) : SymbolicTraceStep := τ.reverse[0]'(by grind)

def firsts (τ : SymbolicTrace) : List SymbolicTraceStep := τ.take <| τ.length - 1
def lasts (τ : SymbolicTrace) : List SymbolicTraceStep := List.reverse <| τ.reverse.take <| τ.length - 1

theorem first_lasts (τ : SymbolicTrace) (hnempty : τ ≠ []): τ = τ.first hnempty :: τ.lasts := by
  induction τ with
  | nil => contradiction
  | cons s τ' ih => simp [first, lasts]

theorem firsts_last (τ : SymbolicTrace) (hnempty : τ ≠ []) : τ = τ.firsts ++ [τ.last hnempty] := by
  induction τ with
  | nil => contradiction
  | cons s τ' ih =>
    cases τ' with
    | nil => simp [firsts, last]
    | cons _ _ => grind [firsts, last]

theorem cons_append_last (τ : SymbolicTrace) (s : SymbolicTraceStep) : s :: τ = firsts (s :: τ) ++ [last (s :: τ) (by grind)] := by
  induction τ generalizing s with
  | nil => simp [firsts, last]
  | cons s' τ' ih =>
    simp [firsts, last]
    specialize ih s'
    have hlast : (τ'.reverse ++ [s'])[0] = (τ'.reverse ++ [s', s])[0] := by
      grind only [= List.getElem_append, = List.getElem_cons]
    simp [firsts, last, hlast] at ih
    exact ih

theorem cons_append (τ : SymbolicTrace) (s : SymbolicTraceStep) : s :: τ = step (firsts (s :: τ)) (last (s :: τ) (by grind)) := by
  grind [step, cons_append_last]

@[elab_as_elim]
noncomputable def rec' {motive : SymbolicTrace → Sort u} (nil : motive [])
  (step : (head : SymbolicTrace) → (tail : SymbolicTraceStep) → motive head →
  motive (head ↷ tail)) (t : SymbolicTrace) : motive t :=
    List.rec (motive := motive) nil
    (cons := fun head tail ih => by
      have h_ne_nil := List.cons_ne_nil head tail
      have h_firsts_last := firsts_last (head :: tail) h_ne_nil
      have h_first_lasts := first_lasts (head :: tail) h_ne_nil
      have h_cons_step := cons_step tail head
      rw [h_cons_step]

      sorry
      --have h_ne_nil := List.cons_ne_nil
      )
    t


def Joinable (τ₁ τ₂ : SymbolicTrace) : Prop :=
  ∃ σ σ', τ₁.last = some (.st σ) ∧ τ₂.first = some (.st σ) ∧ σ ⊆ σ'

def eventTrace (σ : SymbolicState) (V : List Var) (ev : EventMarker) : SymbolicTrace :=
  let σ' := σ.updateList (V.map (fun (v, τ) => ((v, τ), ⋆ τ)))
  ([.st σ] : SymbolicTrace) ↷ (.ev ev) ↷ σ'

def chop (τ₁ τ₂ : SymbolicTrace) : Option SymbolicTrace := match
  τ₁, τ₂ with
  -- This should ideally be something like
  -- | τ ↷ σ, τ' ↷ σ' => if σ ⊆ σ' then some τ ++ τ' ↷ σ else none
  | τ₁, σ'::τ' =>  τ₁.rec'
    (motive := fun _ => Option SymbolicTrace)
    none
    (fun τ σ _ => if σ ⊆ σ' then some (τ ++ σ'::τ') else none)
  | _, _ => none

def appendEvent (τ : SymbolicTrace) (V : List Var) (ev : EventMarker) : Option SymbolicTrace :=
  match τ.last with
  | some (.st σ) => τ.chop (eventTrace σ V ev)
  | _ => none

end SymbolicTrace

abbrev ConditionedST := PathCondition × SymbolicTrace

-- 2.13
namespace Examples

def σ₁ : SymbolicState := [(`x₀, SExpr.expr (Expr.binop .add `Y₀ 42)), (`Y₀, ⋆ .int), (`w₀, 42), (`x₁, `Y₁), (`Y₁, ⋆ .int)]
def pc₀ : PathCondition := [⟨(Expr.binop .gt (Expr.var (`Y₀ ,.int)) (Expr.var (`Y₁ ,.int))), by decide⟩]
def pc₀_τ₀ : ConditionedST := (pc₀, [σ₁] ↷ σ₁.update `x₀ (Expr.val (t:=.int) 17))

end Examples

namespace CondinitionedST

def chop (cst₁ cst₂ : ConditionedST) : Option ConditionedST :=
  Option.map (fun τ => (cst₁.1 ++ cst₂.1, τ)) (cst₁.2.chop cst₂.2)

end CondinitionedST


-- ↷ [(`x₀, SExpr.expr (Expr.binop .add `Y₀ 42)), (`Y₀, ⋆ .int), (`w₀, 42), (`x₁, `Y₁), (`Y₁, ⋆ .int)]



-- Unclear if this is true as of now
/-
theorem concreteState_fullyEvaluated (σ : SymbolicState) (hConcrete : σ.Concrete) :
  ∀ pc : PathCondition, pc.vars ⊆ σ.dom → (List.map pc SExpr.eval).FullyEvaluated := by
  intros e he
  have h := List.mem_of_mem_map he
  simp only [PathCondition, BooleanExpr.isTrue, BooleanExpr.isFalse] at h
  cases h with
  | inl hTrue => left; rw [hTrue]
  | inr hFalse => right; rw [hFalse]
-/
