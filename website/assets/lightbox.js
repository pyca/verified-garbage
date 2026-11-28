// Makes each image of a post a link to its file, which a plain click opens in
// a dialog instead, over the page.
const dialog = document.createElement('dialog');
dialog.className = 'lightbox';
// The image alone is in the dialog, so a button around it closes it, from the
// keyboard too (as Escape does).
const button = document.createElement('button');
button.type = 'button';
button.setAttribute('aria-label', 'Close image');
const full = document.createElement('img');
button.append(full);
dialog.append(button);
document.body.append(dialog);
dialog.addEventListener('click', () => dialog.close());

for (const img of document.querySelectorAll('.post-body img')) {
  if (img.closest('a')) continue;
  const link = document.createElement('a');
  link.className = 'zoom';
  link.href = img.src;
  img.replaceWith(link);
  link.append(img);
  link.addEventListener('click', (event) => {
    // Leave opening it in a new tab or window, or saving it, to the browser.
    if (event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
    event.preventDefault();
    full.src = img.src;
    full.alt = img.alt;
    dialog.showModal();
    dialog.scrollTo(0, 0);
  });
}
