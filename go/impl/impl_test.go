package impl

import (
	"slices"
	"testing"
)

func TestSelect(t *testing.T) {
	a, b := true, false
	Register("test", "a", &a)
	Register("test", "b", &b)
	if got := Packages(); !slices.Contains(got, "test") {
		t.Errorf("Packages = %v", got)
	}
	if got := List("test"); !slices.Equal(got, []string{"a", "b"}) {
		t.Errorf("List = %v", got)
	}
	if Select("test", "b") || !a {
		t.Error("Select chose an implementation the CPU cannot run")
	}
	if !Select("test", "") || a || b {
		t.Errorf("Select(\"\") left a %v, b %v", a, b)
	}
	if !Select("test", "a") || !a || b {
		t.Errorf("Select(a) left a %v, b %v", a, b)
	}
	Reset("test")
	if !a || b {
		t.Errorf("Reset left a %v, b %v", a, b)
	}
}
