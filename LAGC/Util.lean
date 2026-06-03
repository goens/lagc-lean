namespace List

theorem lookup_eq_some_mem {α β} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}  :
  l.lookup a = some b → (a, b) ∈ l := by
      intro hlookup
      obtain ⟨l₁, l₂, hls⟩ := List.lookup_eq_some_iff.mp hlookup
      suffices (a, b) ∈ (a, b) :: l₂ by
        rw [hls.left]
        apply List.mem_append.mpr
        right; exact this
      exact mem_cons_self

end List
